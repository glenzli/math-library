# 第四十章　快速振荡边界权下的 Steklov 谱均匀化

对于圆盘边界上快速振荡的余弦权，本章首先借助 Fourier 二次型估计与极小极大原理证明固定序号的谱收敛，然后针对单一高频权使用剩余类不变性，给出首阶特征值修正。

## 40.1 快速振荡权的二次型小量估计

仍在单位圆盘上用归一边界测度，令固定实常数 $|a|<1$，权为

$$
\rho_N(\theta)=1+a\cos(N\theta),\qquad N\in\mathbb Z_{>0},
$$

因此权值一致落在 $[1-|a|,1+|a|]$。记边界能量和质量为

$$
q(f)=\sum_n|n||f_n|^2,\qquad
b_0(f)=\sum_n|f_n|^2,\qquad b_N(f)=\langle\rho_Nf,f\rangle .
$$

由 Fourier 展开，

$$
b_N(f)-b_0(f)
=a\,\operatorname{Re}\sum_n f_n\overline{f_{n+N}} .
\tag{40.1}
$$

对每一项，$|n|$ 与 $|n+N|$ 中至少一个不小于 $N/2$。先将求和拆分成此两种情况的并（两集合若有重叠，估计绝对值时多算无妨）；对其中 $|n|\ge N/2$ 的部分，Cauchy–Schwarz 给

$$
\sum_{|n|\ge N/2}|f_n f_{n+N}|
\le (2q(f)/N)^{1/2}b_0(f)^{1/2}.
$$

另一部分交换两个下标有同一估计。由 (40.1) 及 $2\sqrt{qb_0}\le q+b_0$，得

$$
\boxed{|b_N(f)-b_0(f)|\le \delta_N(q(f)+b_0(f)),
\qquad \delta_N=|a|\sqrt{2/N}.}
\tag{40.2}
$$

因此 $\rho_N$ 在一致范数下没有趋于一（除非 $a=0$），但作用在能量控制的振型上，其二次质量型已逐渐收敛于均匀权。

## 40.2 极小极大原理给所有固定序号的谱收敛

将谱按包括零频率的非降序列写为 $\lambda_j$（均匀权）与 $\sigma_{N,j}$（权 $\rho_N$），按重数计，$j=0,1,\ldots$；如 $\lambda_0=0,\lambda_1=\lambda_2=1$，一般 $\lambda_{2m-1}=\lambda_{2m}=m$。

对任意非零测试函数，令 $r=q(f)/b_0(f)$。由 (40.2) 的上界可得

$$
\frac{q(f)}{b_N(f)}\ge \frac{r}{1+\delta_N(r+1)}.
$$

右边关于 $r\ge0$ 单调递增（分母恒正，导数为 $(1+\delta_N)/[1+\delta_N(r+1)]^2$），故极小极大原理给

$$
\sigma_{N,j}\ge
\frac{\lambda_j}{1+\delta_N(\lambda_j+1)}.
$$

反方向，取均匀谱的前 $j+1$ 个本征函数张成的子空间，则该空间所有商值 $r\le\lambda_j$。当 $\delta_N(\lambda_j+1)<1$，在此空间 $b_N(f)\ge[1-\delta_N(\lambda_j+1)]b_0(f)$，故

$$
\boxed{
\frac{\lambda_j}{1+\delta_N(\lambda_j+1)}
\le \sigma_{N,j}
\le \frac{\lambda_j}{1-\delta_N(\lambda_j+1)}.}
\tag{40.3}
$$

这给固定序号 $j$ 的 $O_j(N^{-1/2})$ 收敛，零频率保持精确的零。上界要求指定的正分母；当 $j$ 也增长时，不能未经检查把它视为对全谱的统一误差。下面针对固定 $m$、单一余弦权，利用精确结构得到更强结论。

## 40.3 Fourier 剩余类的不变子空间

设 $m\ge1$ 固定，$N>2m$。由[第 39 章](39_weighted_disk_steklov_mode_splitting.md)的频率选择规则，剩余类 $m+N\mathbb Z$ 与 $-m+N\mathbb Z$ 不同。先考虑前一类所张的闭子空间。它的最小均匀频率恰是 $m$，由 $e^{im\theta}$ 唯一实现，其他模的绝对频率至少为 $N-m$。

取 $W$ 为乘 $\cos N\theta$ 的算子。带权广义本征值在该子空间上的第一值 $\sigma$（由能量型紧性达到）至多为 $m$：用 $e^{im\theta}$ 作测试，质量恰为一。第二值至少为 $(N-m)/(1+|a|)$。理由是任意两维子空间内均有非零元素与 $e^{im\theta}$ 平直正交，而该元素具有 $q\ge(N-m)b_0$ 且 $b_N\le(1+|a|)b_0$。因此当 $N$ 更大使 $N-m>m(1+|a|)$ 时，第一值简单且与第二值有大间距。第一本征向量在唯一低频模式上有非零分量，否则其商值至少为同一个高频下界。

令 $P$ 为这一维低频投影、$Q=I-P$（都在此剩余类内），并记 $e_m=e^{im\theta}$。分解低、高频方程如 (39.3)，但此时不必把幅度 $a$ 当成小参数，反而可用大高频下界。令

$$
R_N(\sigma)=
[Q(\Lambda-\sigma I-\sigma a W)Q]^{-1}
$$

为高频空间上的逆。因为 $\sigma\le m$，被逆算子在高频能量型上至少为 $N-m-m(1+|a|)>0$，故逆是正自伴且

$$
\|R_N(\sigma)\|\le [N-m-m(1+|a|)]^{-1}.
$$

低频对角元 $PWP=0$，并且 $QWe_m=\tfrac12(e_{m+N}+e_{m-N})$，故精确 Schur 方程变成

$$
\boxed{m-\sigma=\sigma^2 a^2
\langle QWe_m,R_N(\sigma)QWe_m\rangle .}
\tag{40.4}
$$

右侧非负，且 $\|QWe_m\|_2^2=1/2$，于是

$$
0\le m-\sigma\le
\frac{m^2a^2}{2[N-m-m(1+|a|)]}.
\tag{40.5}
$$

所以在固定幅度下已得到 $O_{m,a}(1/N)$ 界。若 $a\ne0$，第一值为正（此剩余类没有常值零模），且 $QWe_m\ne0$、逆严格正定，因此位移严格向下。另一剩余类的谱由复共轭交换，给同一个第一值。结合 (40.3)，当 $N$ 足够大，整个圆盘谱中只有两本征值在 $m$ 附近，故这两份子空间的第一值恰对应 $\sigma_{N,2m-1}=\sigma_{N,2m}$。

## 40.4 固定振幅时的首阶特征值修正

在高频空间记 $\Lambda_Q=Q\Lambda Q$（只取其在 $Q$ 空间的部分）。其逆范数至多为 $(N-m)^{-1}$。由预解恒等式，

$$
R_N(\sigma)-\Lambda_Q^{-1}
=R_N(\sigma)\,\sigma Q(I+aW)Q\,\Lambda_Q^{-1},
$$

故两逆之差的算子范数为 $O_{m,a}(N^{-2})$。又直接计算

$$
\begin{aligned}
\langle QWe_m,\Lambda_Q^{-1}QWe_m\rangle
&=\tfrac14\left(\frac1{N+m}+\frac1{N-m}\right)\\
&=\frac{N}{2(N^2-m^2)}
=\frac1{2N}+O_m(N^{-3}).
\end{aligned}
$$

由 (40.5) 知 $\sigma=m+O_{m,a}(N^{-1})$，代入 (40.4) 就得到固定 $m,a$ 下

$$
\boxed{\sigma_{N,2m-1}=\sigma_{N,2m}
=m-\frac{m^2a^2}{2N}+O_{m,a}(N^{-2}).}
\tag{40.6}
$$

这与第 39 章 $k=N>2m$ 时、先令幅度小的二阶频率位移具有相同的高频首项。但这里是先固定任意 $|a|<1$，再令振荡频率 $N$ 趋于无穷，通过高频预解控制了其他阶的累计影响。两种极限的顺序不能不加证明地互换。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 若 $f$ 只含 Fourier 频率 $|n|\le M$，且 $N>2M$，直接证明 $b_N(f)=b_0(f)$。说明这是否意味着这些测试函数已经是全部对应的精确本征函数。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 用 (40.3) 给 $a=1/2,N=800$ 时第一正本征值的上下界，注意上界分母的条件。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 令 $m=2,a=1/2,N=20$，计算 (40.5) 给的单一剩余类第一值下降上界，并给出 (40.6) 的首项近似值。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 若 $N>2m$，证明复共轭将剩余类 $m+N\mathbb Z$ 与 $-m+N\mathbb Z$ 的本征问题互相交换。因此它们的第一值精确相等，而不是仅相差 $O(1/N)$。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 比较小幅度公式 (39.6) 中 $k=N>2m$ 的系数与 (40.6)。在 $m=1$、$a=1/3$ 固定时写出后者的首项，并解释为什么前者的小幅度余项自身尚不足以推出后者。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
