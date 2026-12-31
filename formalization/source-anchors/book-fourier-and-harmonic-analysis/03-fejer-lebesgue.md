# Fejér 核与 Lebesgue 卷积

命题 #h-ec6861e63436a150（Fejér 核的公式与可积周期函数的卷积）：设 $N\ge1$。核 $F_{N-1}$ 的频率 $|k|<N$ 的权重为 $1-|k|/N$，且 $F_{N-1}(t)=N^{-1}|\sum_{j=0}^{N-1}e^{ijt}|^2$。对任意 $2\pi$ 周期的 Lebesgue 可积函数，$S_nf=f*D_n$、$\sigma_{N-1}f=f*F_{N-1}$，其中卷积用 $dt/(2\pi)$。平均保留带内系数并按上述权重缩放，带外系数为零。

命题 #h-a363e8e97bab3ea9（Fejér 核的非负性、单位质量与逐点尾界）：对 $N\ge1$，$F_{N-1}$ 非负、偶，归一化整周期积分为一。在 $2\pi\mathbb Z$ 处取值 $N$，其余处为 $\sin^2(Nt/2)/(N\sin^2(t/2))$。若 $0<\delta\le |t|\le\pi$，则 $F_{N-1}(t)\le 1/(N\sin^2(\delta/2))$。
