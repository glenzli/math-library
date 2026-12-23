# 第十章　给共轭梯度换尺度，而不丢掉对称性

对称正定方程 $Ax=b$ 中，如果有些方向很硬、有些方向很软，共轭梯度可能需要很多步才能补齐误差。挑一个容易解的矩阵 $P$ 来近似这些方向的刚度，可以改变迭代看到的谱。但不能简单把 $P^{-1}A$ 交给按欧氏对称性推导的共轭梯度：它通常并不欧氏对称。本章说明如何正确换尺度，如何从预条件残差估计原方程误差，以及为什么少数远离谱团的特征值不一定和很宽的谱一样麻烦。

## 10.1 正定预条件和普通 CG 是哪个坐标里的同一件事

设 $A,P\in\mathbb R^{n\times n}$ 对称正定，记 $x_*=A^{-1}b$、$r(x)=b-Ax$、$\|v\|_A^2=v^\mathsf TAv$。取 $P=CC^\mathsf T$ 的一个可逆因子分解。令 $y=C^\mathsf T x$，则
$$
By=d,\qquad B=C^{-1}AC^{-\mathsf T},\quad d=C^{-1}b .
$$
矩阵 $B$ 对称正定，并相似于 $P^{-1}A$，因为 $B=C^\mathsf T(P^{-1}A)C^{-\mathsf T}$。在 $x$ 坐标，$P^{-1}A$ 虽通常不欧氏对称，却关于 $\langle u,v\rangle_P=u^\mathsf T P v$ 自伴。下面的递推不用显式算 $C$，也不需要形成 $P^{-1}$；每一步只解一遍 $Pz=r$。

**定理 10.1（与坐标变换等价的 PCG）。** 取初值 $x_0$ 和 $r_0=b-Ax_0$。若残差不为零，令 $z_0=P^{-1}r_0,p_0=z_0$。随后使用
$$
\begin{aligned}
\alpha_k&=\frac{r_k^\mathsf Tz_k}{p_k^\mathsf T A p_k},&
x_{k+1}&=x_k+\alpha_kp_k,&
r_{k+1}&=r_k-\alpha_kAp_k,\\
z_{k+1}&=P^{-1}r_{k+1},&
\beta_k&=\frac{r_{k+1}^\mathsf Tz_{k+1}}{r_k^\mathsf Tz_k},&
p_{k+1}&=z_{k+1}+\beta_kp_k .
\end{aligned}
$$
若 $r_{k+1}=0$ 则停止，不需继续更新方向。在精确算术中，这和对 $B$ 用普通 CG 后还原所得的 $x_k$ 相同。特别地，所有未停止的分母都正，$x_k$ 是 $x_0+\mathcal K_k(P^{-1}A,P^{-1}r_0)$ 中的 $A$ 能量误差最小者。

**证明。** 第六章 CG 算法中，设 $B$ 系统的残差和方向为 $\widetilde r_k,\widetilde p_k$。由坐标关系
$$
\widetilde r_k=C^{-1}r_k=C^\mathsf T z_k,\qquad
\widetilde p_k=C^\mathsf T p_k .
$$
这两式在初值成立，且 $\|\widetilde r_k\|_2^2=r_k^\mathsf Tz_k$、$\widetilde p_k^\mathsf T B\widetilde p_k=p_k^\mathsf TAp_k$。把普通 CG 的方向更新左乘 $C^{-\mathsf T}$，残差更新左乘 $C$，就得到给出的比值与向量更新，归纳保持对应。由[第六章](06_conjugate_gradients_and_krylov_spaces.md)定理 6.5，$B$ 系统有正分母与 Krylov 子空间的能量最优性。因 $C^{-\mathsf T}\widetilde r_0=P^{-1}r_0$，且 $C^{-\mathsf T}B=(P^{-1}A)C^{-\mathsf T}$，还原后的搜索空间是所列一个。同时 $\|C^\mathsf T(x_*-x)\|_B^2=\|x_*-x\|_A^2$，正好保留原能量误差。

这也解释了为什么不能用任意可逆矩阵或每步随意换一次三角求解来替代 $P$：上面的证明要求一个固定的对称正定矩阵作用。普通 CG 及其多项式结构可查 [Hestenes 与 Stiefel 的原论文](https://nvlpubs.nist.gov/nistpubs/jres/049/jresv49n6p409_A1b.pdf)。

## 10.2 有两个谱界时，残差可以当作证书

**命题 10.2（谱比较、收敛因子与误差证书）。** 若存在 $0<\ell\le u$ 使对任意 $v$
$$
\ell\,v^\mathsf TPv\le v^\mathsf TAv\le u\,v^\mathsf TPv,
$$
则 $B$ 的谱位于 $[\ell,u]$，且对任意近似 $x$、
$r=b-Ax$，有
$$
u^{-1/2}\sqrt{r^\mathsf TP^{-1}r}
\le\|x_*-x\|_A
\le \ell^{-1/2}\sqrt{r^\mathsf TP^{-1}r}.
$$
若 $\ell<u$，PCG 在第 $k$ 步的能量误差不超过 $2((\sqrt{u/\ell}-1)/(\sqrt{u/\ell}+1))^k\|x_*-x_0\|_A$；若 $\ell=u$，至多一步求解。

**证明。** 令 $v=C^{-\mathsf T}y$，两个二次型分别化成 $\|y\|_2^2$ 和 $y^\mathsf TBy$，谱的位置随即得到。变换后的残差 $\widetilde r=C^{-1}r$ 满足 $\|\widetilde r\|_2^2=r^\mathsf TP^{-1}r$；而 $\|x_*-x\|_A^2=\widetilde r^\mathsf T B^{-1}\widetilde r$。在 $B$ 的正交特征基上，$B^{-1}$ 的谱在 $[1/u,1/\ell]$，给出证书。非退化区间的收敛界是第六章 Chebyshev 多项式界作用于 $B$；退化区间使 $B=\ell I$，普通 CG 一步消掉残差。

**例 10.3（尺度近似不必完全相等）。** 取 $A=\operatorname{diag}(1,25)$、$P=\operatorname{diag}(1,20)$，则 $B=\operatorname{diag}(1,5/4)$。原谱比是 $25$，预条件后是 $5/4$。对右端 $(1,1)^\mathsf T$ 和 $x_0=0$，初方向 $p_0=(1,1/20)^\mathsf T$，步长为 $(21/20)/(17/16)=84/85$。第一步后原残差是 $(1/85,-4/17)^\mathsf T$：第二坐标并不小到和第一坐标一样，但实际停止证书应看 $r^\mathsf T P^{-1}r$ 并结合谱下界 $a=1$，而不是单看最大的残差坐标。对较大的问题还必须比较应用 $P^{-1}$ 的花费，谱比改善本身不是时间节省的证明。

## 10.3 远处少数特征值可以先消去

**定理 10.4（主谱团与少数上侧离群点）。** 假设 $B$ 的谱由一个区间 $[\ell,u]$、$0<\ell<u$，以及该区间右侧 $s$ 个不同谱点 $\theta_1,\ldots,\theta_s>u$ 包含。对 $k\ge s$，精确算术中的 PCG 满足
$$
\|x_*-x_k\|_A\le
   2\left(\frac{\sqrt{u/\ell}-1}{\sqrt{u/\ell}+1}\right)^{k-s}
     \|x_*-x_0\|_A .
$$

**证明。** 在 $B$ 坐标依[第六章](06_conjugate_gradients_and_krylov_spaces.md)命题 6.8 比较次数至多为 $k$ 且 $p(0)=1$ 的误差多项式。取
$$
p(t)=q_{k-s}(t)\prod_{i=1}^s(1-t/\theta_i),
$$
其中 $q_{k-s}$ 是在 $[\ell,u]$ 上的归一化 Chebyshev 比较多项式。离群点被直接置零；主谱团 $0<t\le u<\theta_i$ 上每个附加因子在 $0$ 与 $1$ 之间，因此不会放大主谱团上的误差。于是 $\max_{\lambda\in\operatorname{spec}B}|p(\lambda)|$ 至多为所列上界常数；再由谱展开和最优性导出范数估计。

这个结论按**不同谱点**计数，离群特征值的重数不额外耗费多项式次数。对于下侧离群点，消去因子可能在主谱团反而大于 $1$，不能原样引用这个上界。这里的谱与正交性论证是精确算术的；实际停止时最好重新计算 $b-Ax_k$ 来检验递推残差，再用可靠的谱界判断误差。

## 习题

<div data-mb-exercise="ch10-ex01">

**习题 10.1。** 取 $A=\begin{pmatrix}4&1\\1&3\end{pmatrix}$、$P=\operatorname{diag}(4,3)$、右端 $(1,2)^\mathsf T$、$x_0=0$。求第一步的 $p_0,\alpha_0,x_1,r_1$，并检验 $r_1$ 与 $p_0$ 欧氏正交。

</div>

<div data-mb-exercise="ch10-ex02">

**习题 10.2。** 对任意对称正定 $A$，证明取 $P=A$ 时若初值未解方程则一步求出精确解。若 $P=c I$、$c>0$，解释为什么产生的 $x_k$ 和普通 CG 完全相同而不只是极限相同。

</div>

<div data-mb-exercise="ch10-ex03">

**习题 10.3。** 知道 $2P\preceq A\preceq8P$，某步重新计算的残差满足 $r^\mathsf TP^{-1}r=10^{-8}$。给出能量误差的上下界；若需保证能量误差不超过 $10^{-5}$，能否就此停止？

</div>

<div data-mb-exercise="ch10-ex04">

**习题 10.4。** 在定理 10.4 的证明中，若唯一离群点为 $\theta=\ell/3$，说明消去因子已经在 $t=\ell$ 处放大了主谱团。为什么不能仍按「先花一步消去离群点，主谱团的界不变」来复用原证明？

</div>

<div data-mb-exercise="ch10-ex05">

**习题 10.5。** 取 $A=I$，用 $P=\begin{pmatrix}1&3\\0&1\end{pmatrix}$、$r_0=(1,1)^\mathsf T$。计算 $r_0^\mathsf TP^{-1}r_0$，指出把这个可逆 $P$ 代入定理 10.1 的递推时哪项正性保证失效。

</div>
