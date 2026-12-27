# #h-39e72228e648a496 紧支连续函数的一致连续性（Mathlib 直接复用）

教材《点集拓扑》第178章命题178.2；固定原文及哈希见来源索引。本对象两个标准结论均直接调用 Mathlib 已有声明，不新增同义命名定理。

命题 #h-e7e5263abb1e376a（紧支连续函数有界且一致连续）：设 $X$ 为真度量空间，$f:X\to\mathbb R$ 为连续函数且具有紧支集。则存在实数 $C$ 使任意 $x\in X$ 都有 $|f(x)|\le C$，且 $f$ 一致连续，即对每个 $\varepsilon>0$ 存在 $\delta>0$ 使对任意 $x,y\in X$，若 $d(x,y)<\delta$ 则 $|f(x)-f(y)|<\varepsilon$。

证明（标准库直接复用）。Mathlib 的 Continuous.bounded_above_of_compact_support 给紧支连续映射的全局范数界，配合 Real.norm_eq_abs 得到实际实值函数的全局绝对值界。HasCompactSupport.uniformContinuous_of_continuous 直接给实际一致连续性；Metric.uniformContinuous_iff 与 Real.dist_eq 将它展开为原文全局的度量 epsilon–delta 估计。上述结果事实上不要求空间为真度量空间；匿名 Lean 例分别检验原文合取及全局量词形式，并检验不依赖真度量假设的更强标准结果。源索引绑定真实 Mathlib 声明及其公理，无新增命名包装定理。
