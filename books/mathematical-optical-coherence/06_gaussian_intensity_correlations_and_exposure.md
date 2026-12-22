# 第六章　从强度相关读相干：高斯场与有限曝光

干涉仪把两路振幅放在一起相加，再去看亮暗。现在换一个量法：两路各配一个只记录强度的探测器，分别记下它们何时变亮、何时变暗。两束光没有在探测器前相加，但记录的涨落有时仍会同步。这个办法能读到多少相干信息，要看振幅的统计分布；就算已知所有二阶相干数据，换一种产生振幅的方式，也可能得到不同的同步强度。曝光时间又会把快涨落洗掉，不能把一帧照片当成瞬时读数。

## 6.1　四个振幅的平均，何时由二阶量决定

设整数 $M\ge1$，$(E_1,\ldots,E_M)$ 是复随机振幅，实部与虚部合起来是一个实联合高斯向量，允许协方差退化。暂设 $\mathbb E E_j=0$，对 $1\le j,m\le M$ 定义
$$
I_j=|E_j|^2,\qquad K_{jm}=\mathbb E(\overline{E_j}E_m),\qquad
J_{jm}=\mathbb E(E_jE_m).
$$
$K$ 沿用第四章的共轭顺序。若所有 $J_{jm}=0$，称中心化复高斯场为**正则复高斯场**（proper complex Gaussian）。例如 $Z=(X+iY)/\sqrt2$，其中 $X,Y$ 是独立标准实高斯量，就有 $\mathbb E|Z|^2=1$、$\mathbb E Z^2=0$；独立的这类 $Z$ 经确定的复线性组合仍满足该条件。这个条件比只让各路的 $J_{jj}$ 为零更强。

**定理 6.1（强度的高斯矩公式）。** 对任意中心化的联合复高斯振幅，
$$
\operatorname{Cov}(I_j,I_m)=|K_{jm}|^2+|J_{jm}|^2 .
\tag{6.1}
$$
若是正则复高斯，且 $K_{jj}K_{mm}>0$，定义 $\gamma_{jm}=K_{jm}/\sqrt{K_{jj}K_{mm}}$ 及归一化强度相关
$$
g^{(2)}_{jm}=\frac{\mathbb E(I_j I_m)}{\mathbb E I_j\,\mathbb E I_m};
$$
则
$$
g^{(2)}_{jm}=1+|\gamma_{jm}|^2.
\tag{6.2}
$$
它可恢复 $|\gamma_{jm}|$，不能从这一个实值读出相干相位。

**证明。** 先看中心化实高斯量 $X_1,\ldots,X_4$，允许它们有线性关系或来自同一分量。令实协方差为 $\Sigma$，它们的联合矩生成函数为 $\exp(t^{\mathsf T}\Sigma t/2)$。取包含一次 $t_1,t_2,t_3,t_4$ 的项，来自两组二次项，给出
$$
\mathbb E(X_1X_2X_3X_4)
=\mathbb E(X_1X_2)\mathbb E(X_3X_4)
+\mathbb E(X_1X_3)\mathbb E(X_2X_4)
+\mathbb E(X_1X_4)\mathbb E(X_2X_3).
$$
这对实高斯向量的复线性组合也成立，由两边的多重线性性对实部和虚部分别展开即可。代入 $(\overline E_j,E_j,\overline E_m,E_m)$，三项分别是 $K_{jj}K_{mm}$、$|J_{jm}|^2$、$|K_{jm}|^2$。减去平均强度的乘积得到 (6.1)，再归一化得 (6.2)。若任一路平均强度为零，该路振幅几乎处处为零，其强度协方差也为零，但不能用零强度作归一化的分母。证毕。

式 (6.2) 常称为 Siegert 关系。这是光场统计模型的推论，不是任意相干场满足的恒等式。比如两路都取 $E_1=E_2=e^{i\Theta}$、$\Theta$ 在 $[0,2\pi)$ 上均匀时，均值和 $J$ 仍为零，$K_{jm}=1$，但强度恒为 $1$，故 $g^{(2)}_{12}=1$。把两路改成同一个标准正则复高斯量 $Z$，$K,J$ 都一样，强度相关却变成 $2$。在高斯情形中，越相干的两路越常一起出现大的强度；上述相位模型完全没有强度涨落。

## 6.2　合并几个相干模，涨落会变多还是变少

取一组确定的非负权重 $w_1,\ldots,w_M$，测总量 $Q=\sum_j w_j I_j$，对应各取光位置、通道或采样时刻的强度加权。设场为中心化正则复高斯，记 $D=\operatorname{diag}(w_1,\ldots,w_M)$、$B=D^{1/2}K D^{1/2}$。式 (6.1) 直接给
$$
\mathbb E Q=\operatorname{tr}B,\qquad
\operatorname{Var}Q=\operatorname{tr}(B^2).
\tag{6.3}
$$
因为矩阵元 $B_{jm}=\sqrt{w_jw_m}K_{jm}$，$\operatorname{tr}(B^2)=\sum_{j,m}|B_{jm}|^2$，恰好是所有加权协方差之和。若 $r=\operatorname{rank}B>0$，记正特征值为 $\lambda_1,\ldots,\lambda_r$，定义
$$
n_{\mathrm{eff}}=\frac{(\mathbb E Q)^2}{\operatorname{Var}Q}
=\frac{(\sum_a\lambda_a)^2}{\sum_a\lambda_a^2}.
$$
权重非负保证 $B\succeq0$。正特征值的交叉项都非负，给 $n_{\mathrm{eff}}\ge1$；由 Cauchy–Schwarz 得 $n_{\mathrm{eff}}\le r$，上界恰在这 $r$ 个特征值相等时达到。$n_{\mathrm{eff}}$ 是用相对强度方差定义的有效模数，不必是整数，不能把它当作秩的精确计数。

**例 6.2（两个同样亮的探测位置）。** 两路平均强度各为 $I>0$，取 $Q=I_1+I_2$。若互不相关，则 $\mathbb E Q=2I$、$\operatorname{Var}Q=2I^2$，有效模数是 $2$。若 $E_2=e^{i\phi}E_1$，两个强度样值每次相同，故方差为 $4I^2$，有效模数是 $1$。只增加探测器数目，并不自动增加可平均掉的独立涨落。

## 6.3　一段曝光把相关函数加权平均

设 $E(t)$ 为联合可测的中心化正则复高斯过程：每个有限时刻向量都满足第 6.1 节的条件。设平均强度恒为 $I>0$，其二阶相关只随时差变化，写成 $\mathbb E(\overline{E(t)}E(t+\tau))=I g_1(\tau)$。于是 $g_1(0)=1$、$g_1(-\tau)=\overline{g_1(\tau)}$、$|g_1|\le1$。曝光时间 $T>0$，理想探测读数设为一段时间的平均强度
$$
Q_T=\frac1T\int_0^T|E(t)|^2\,dt.
$$
它不是先把振幅平均再平方。这里 $T,\tau$ 都用时间单位；$Q_T$ 和 $|E(t)|^2$ 的强度单位相同。

**定理 6.3（矩形曝光的三角权重）。** 在这些假设下，$\mathbb E Q_T=I$，相对方差是
$$
\frac{\operatorname{Var}Q_T}{I^2}
=\frac{2}{T^2}\int_0^T(T-\tau)|g_1(\tau)|^2\,d\tau .
\tag{6.4}
$$
若 $g_1$ 在 $0$ 连续，$T\downarrow0$ 时该相对方差趋 $1$；若 $\int_0^\infty |g_1(\tau)|^2\,d\tau<\infty$，则
$$
\lim_{T\to\infty} T\frac{\operatorname{Var}Q_T}{I^2}
=2\int_0^\infty |g_1(\tau)|^2\,d\tau .
\tag{6.5}
$$

**证明。** 对强度积分用 Tonelli 得均值。瞬时强度四阶矩计算给 $\mathbb E|E(t)|^4=2I^2$，Cauchy–Schwarz 使两个时刻的强度乘积的期望不超过 $2I^2$，所以在有限曝光窗口内可用 Fubini 计算方差。由 (6.1)，两个时刻的协方差为 $I^2|g_1(t-s)|^2$。在 $[0,T]^2$ 中对时差积分，固定时差 $\tau$ 的可用起点长度是 $T-|\tau|$（$|\tau|\le T$），再用偶性即得 (6.4)。短曝光时，$|g_1(\tau)|^2$ 在 $0\le\tau\le T$ 一致趋近 $1$，而三角权重的积分为 $1$。长曝光时，把 $T$ 乘进 (6.4)，被积函数写成 $2(1-\tau/T)_+|g_1(\tau)|^2$，用可积性做控制收敛即得 (6.5)。证毕。

**例 6.4（指数衰减的相干）。** 若在这个模型中 $g_1(\tau)=e^{-\kappa|\tau|}$、$\kappa>0$（单位为逆时间），直接积分得
$$
\frac{\operatorname{Var}Q_T}{I^2}
=\frac{2(2\kappa T-1+e^{-2\kappa T})}{(2\kappa T)^2}.
$$
当 $\kappa T$ 小时它接近 $1$，当 $\kappa T$ 大时它约为 $1/(\kappa T)$。若场是 $E(t)=\sqrt I\,Z e^{i\omega t}$，同一个随机振幅贯穿整个窗口，$|g_1|\equiv1$，长曝光也不能减少这份涨落；因此 (6.5) 的可积性条件不能去掉。

本节计算的是理想的**光强涨落**。若还用条件 Poisson 模型描述计数，例如给定 $Q_T$ 时读数 $N$ 的均值与方差都是 $\eta TQ_T$（$\eta>0$ 为确定换算因子），则全方差公式给 $\operatorname{Var}N=\mathbb EN+(\eta T)^2\operatorname{Var}Q_T$，第一项不是场的相干涨落。把相机读出的全部方差都归入 (6.4)，会混淆两种来源。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（相位信息到底丢在哪）。** 取两个独立标准正则复高斯量 $Z_1,Z_2$、两个强度常数 $A,B>0$，以及 $c\in\mathbb C$、$|c|\le1$。设 $E_1=\sqrt A Z_1$、$E_2=\sqrt B(cZ_1+\sqrt{1-|c|^2}Z_2)$。计算复相干度、两路强度的协方差及归一化强度相关。把 $c$ 改为 $ic$ 后，哪个量改变？

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（每一路看起来正则，混在一起却不是）。** 令 $Z$ 是标准正则复高斯量，取 $E_1=Z$、$E_2=\overline Z$。计算 $K_{12}$、$J_{11}$、$J_{22}$、$J_{12}$ 和 $g^{(2)}_{12}$，并从两个强度本身核对答案。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（不去掉稳定振幅会发生什么）。** 写 $E_j=a_j+U_j$，其中 $a_j$ 确定，$U$ 是中心化的正则复高斯向量。记 $K^U_{jm}=\mathbb E(\overline{U_j}U_m)$。推导两路强度的协方差公式；取 $U_1=U_2=Z$、$a_1=1$、$a_2=-1$，验证强度协方差可以为负。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（两个独立模的有效数）。** 取 $Q=\lambda_1|Z_1|^2+\lambda_2|Z_2|^2$，其中 $Z_1,Z_2$ 独立标准正则复高斯，$\lambda_1,\lambda_2>0$。计算 $n_{\mathrm{eff}}$，并求总权重 $\lambda_1+\lambda_2$ 固定时最小的相对方差。若一项权重趋零，相对方差和有效模数各趋多少？

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（只有两个频率时，长曝光能消掉多少）。** 取 $E(t)=\sqrt I[Z_1\cos(\omega t)+Z_2\sin(\omega t)]$，$I,\omega>0$，$Z_1,Z_2$ 独立标准正则复高斯。求 $g_1$ 和 $Q_T$ 的相对方差，指出大 $T$ 时是否趋零。可以在方形曝光窗口中用 $\cos^2(\omega\tau)=[1+\cos(2\omega\tau)]/2$。

</div>
