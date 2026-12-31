# 局部连续函数的 Fejér 平均

习题 #h-c592e36b61fdcbd2（紧集上的局部一致收敛）：设 $f$ 是 Lebesgue 可积的 $2\pi$ 周期函数，且在开集 $U\subset\mathbb R$ 上连续。若非空紧集 $K\subset U$，证明 Fejér 平均 $\sigma_{N-1}f$ 在 $K$ 上一致收敛到 $f$。允许 $f$ 在 $U$ 外无界。

解答 #h-bde4a2d46f638333（对应 @h-c592e36b61fdcbd2）：把 $K$ 的一个紧邻域取在 $U$ 内，以其一致连续性选 $\delta>0$。对 $x\in K$，在 $|t|<\delta$ 处用单位质量将误差控制在 $\varepsilon/2$。远处用 Fejér 核的逐点上界和整周期平移不变性，所得上界为 $(\|f\|_1+M)/(N\sin^2(\delta/2))$，其中 $M=\sup_{x\in K}|f(x)|$。两个选择都可对 $x\in K$ 一致作出。
