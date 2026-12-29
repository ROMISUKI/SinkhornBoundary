# 高维非仿射 Sinkhorn 偏差的二阶项 · Lean 4

[中文结论与公式](NonAffineSinkhorn/Progress.md) · [英文推导](NonAffineSinkhorn/Derivation.md) · [本轮复核](NonAffineSinkhorn/IndependentReview-v2.md) · [第一版复核](NonAffineSinkhorn/IndependentReview.md)

对应[原稿末尾问题 (i)](SinkhornBoundary/manuscript/boundary_manuscript.tex#L990)。

- **原假设下的结论。** `Radial.lipschitz_obstruction` 排除普遍存在的常数二阶系数。`lipschitz_cluster_interval` 证明每对数据的归一化二阶余项都有非空紧区间作为聚点集。该区间可能退化成一点。
- **逐对判断与求值。** `Grid.cauchy_iff`、`Grid.criterion` 和 `Grid.cluster` 用两侧精确单元概率和代表点距离，分别给出存在性、系数值及全部聚点的序列判据。每一项都是有限和；判据要考察整列数的收敛性，未给出有限步判定算法。
- **几何公式。** 在原域和传输条件下，源密度在闭域为 \(C^1\)，势有 \(C^3\) 邻域延拓时，`nonaffine_expansion` 给出完整的 \(\varepsilon^2\) 系数及 \(o(\varepsilon^2)\) 余项。最弱局部正则性条件仍未确定。

本包含 159 个本题模块（含入口）和所需的 134 个 SinkhornBoundary 模块。[专项审计](NonAffineSinkhorn/Audit.log) 1,737 对，[直接核对](NonAffineSinkhorn/Direct.log) 8 对，合计 1,745 对。所附原稿用于定位问题，审计限于本题和实际导入的依赖。

[直接核对的 Lean 文件](Audit/NonAffineSinkhornDirect.lean)用全平方范数的非负积分定义目标，并在每个 \(d=k+2\) 上检查同一非仿射映射下的两组数据。[隔离构建](NonAffineSinkhorn/CleanBuild.log)从空的项目编译目录开始，复用外部依赖。[全局公理检查](NonAffineSinkhorn/CleanAudit.log)与[内核重放](NonAffineSinkhorn/Replay.log)分别覆盖独立工程及本题入口的全部本地导入。

## 复验

[工程入口](Formalization.lean) · [本题入口](Formalization/NonAffineSinkhorn.lean) · [全局审计](Audit/All.lean) · [专项检查](Audit/NonAffineSinkhorn.lean)

版本：Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。
解压后进入本 README 所在目录。需安装 Elan、Git、Python 3；本包不含本机的 `.lake` 或工具链。
首次在新机器上运行需联网下载依赖，建议使用较短的解压路径。

```powershell
lake exe cache get
python -B -X utf8 NonAffineSinkhorn/reproduce.py
```

脚本扫描占位证明和内核检查选项，执行 `lake build`，核对磁盘源码与实际导入的模块，
遍历全部项目声明的公理依赖，随后逐一运行 `#check` 和 `#print axioms`。
公理白名单仅为 `propext`、`Classical.choice`、`Quot.sound`。全部通过后生成 `Audit/results.txt`。
包内文件的 SHA-256 摘要见 `SHA256SUMS`，清单本身和复验生成的文件除外。

[复验脚本](NonAffineSinkhorn/reproduce.py)首先核对包内摘要与现有审计清单，然后调用 `Audit/verify.py --record` 重新构建和执行三份审计，最后重放证明。它把本机的审计与重放输出分别写入 `Audit/results.txt`、`Audit/replay.txt`，并逐份比对随包原始记录。复验前请保留源码及文档的原始字节和换行符。

## 分步核验

如需单独运行某一步，构建后可使用以下命令：

```powershell
python -B -X utf8 Audit/verify.py --record
python -B -X utf8 NonAffineSinkhorn/check_audit.py
lake env lean -j2 -M 8192 --run NonAffineSinkhorn/Replay.lean
```

重放以外部依赖为初始环境，另从证明体及类型遍历传递依赖。该步骤使用 Lean 4.36.0 内核，不重新编译 Lean 或 Mathlib。第一版的审计输出保存在 `NonAffineSinkhorn/Audit-v1.log`。

另可用 `lake env python -B -X utf8 NonAffineSinkhorn/check_modules.py --jobs 2` 复跑[逐模块检查](NonAffineSinkhorn/Leanchecker.log)。此命令为每个含声明的本地模块单独启动官方 `leanchecker`，用时较长。
