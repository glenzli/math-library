# 第三章　灰层平衡的温度曲线怎样从边界确定

已知源函数时，可以顺着每个方向算出强度。现在让板层自己发射，并要求每一层吸收的辐射功率恰由发射抵消。此时源函数的大小也成为未知量。角矩方程能够确定净通量沿深度保持恒定；在两流模型中，两个入射面的数据还能唯一确定通量及整个温度剖面。即使通量相同，换一种角度边界模型也会改变顶部温度。

## 3.1　频率积分和辐射平衡是两步

取与[第一章](01_optical_depth_and_finite_slab_transfer.md)相同的静态有限板层，仍只考虑真实吸收和各向同性发射。现在加入**灰吸收**假设，$\alpha_\nu(z)=\alpha(z)>0$ 与 $\nu$ 无关。这样所有频率可以用同一个向内深度 $\tau$。设物质温度 $\Theta(\tau)\ge0$ 连续，在**局部热力学平衡**的发射模型中取 $j_\nu=\alpha B_\nu(\Theta)$，其中 $B_\nu$ 是 Planck 比强度。这是物质发射定律的输入。其频率积分是

$$
B(\Theta)=\int_0^\infty B_\nu(\Theta)\,\mathrm d\nu
=\frac{\sigma_{\mathrm{SB}}}{\pi}\Theta^4,
\tag{3.1}
$$

其中 $\sigma_{\mathrm{SB}}$ 为 Stefan–Boltzmann 常数，$B(0)=0$。量纲为 $\mathrm{W\,m^{-2}\,sr^{-1}}$。这个定律给定了各层在其温度下的源强度。[Dullemond，Radiative Transfer 讲义，§4.6.1，式 (4.142)–(4.148)](https://www.ita.uni-heidelberg.de/~dullemond/lectures/radtrans_2013/Chapter_4_part2.pdf#page=21)

设非负的入射频谱可积分，且积分后的入射强度在各角度上有共同上界。用 $I=\int_0^\infty I_\nu\,\mathrm d\nu$ 表示全频强度。由于 (1.2) 中的指数核不再依赖频率，频率积分与源项路径积分可交换，其非负性保证了 Tonelli 定理的适用。积分结果仍有 (1.2) 的形式，源函数现在为 $S=B(\Theta)$，边值为频率积分后的入射强度。在有限板层上，$B(\Theta)$ 连续有界，故角矩及其导数满足第二章的结论。

本章假定没有需要用辐射补偿的其他热源或能量输运。**局部辐射平衡**指各层没有净的辐射加热。真实吸收与热发射给出的净加热为 $4\pi\alpha(J-S)$。由于 $\alpha>0$，辐射平衡等价于

$$
S=J,\qquad H'=0,\qquad K'=H .
\tag{3.2}
$$

其中等式 $S=J$ 来自热收支；后两条由精确角矩方程推出。辐射平衡因此使 $K$ 对 $\tau$ 为仿射函数。要从它进一步求平均强度和温度，必须使用更多角度信息，例如明确选定的两流闭合。

## 3.2　两个入射值唯一确定有限灰层的解

用[第二章](02_angular_moments_and_two_stream_closure.md)的两个方向 $\pm\mu_\ast$、等权求积，并在离散模型中施加辐射平衡 $S=J_2$。设顶部向下入射为 $I_-(0)=b_{\mathrm t}\ge0$，底部向上入射为 $I_+(\tau_b)=b_{\mathrm b}\ge0$。未知量包括两个方向强度和源函数。

**定理 3.1（有限灰层的两流平衡）。** 给定上述数据且 $\tau_b>0$、$0<\mu_\ast\le1$，两流辐射平衡有唯一的 $C^1$ 方向解。记

$$
\Delta=b_{\mathrm b}-b_{\mathrm t},\qquad D=\tau_b+2\mu_\ast>0 .
$$

则

$$
\begin{aligned}
H_2&=\frac{\mu_\ast^2\Delta}{D},&
J_2(\tau)&=b_{\mathrm t}+\frac{\tau+\mu_\ast}{D}\Delta,\\
I_-(\tau)&=b_{\mathrm t}+\frac{\tau}{D}\Delta,&
I_+(\tau)&=b_{\mathrm t}+\frac{\tau+2\mu_\ast}{D}\Delta .
\end{aligned}
\tag{3.3}
$$

净向上通量为 $4\pi H_2$，且对应温度由 $\Theta(\tau)^4=(\pi/\sigma_{\mathrm{SB}})J_2(\tau)$ 唯一给出。

**证明。** 由离散角矩方程 (2.4)，$S=J_2$ 给 $H_2'=0$，进而 $J_2(\tau)=J_2(0)+H_2\tau/\mu_\ast^2$。顶部入射条件给

$$
J_2(0)-\frac{H_2}{\mu_\ast}=b_{\mathrm t}.
$$

底部入射条件给

$$
J_2(0)+\frac{H_2\tau_b}{\mu_\ast^2}+\frac{H_2}{\mu_\ast}
=b_{\mathrm b}.
$$

两式相减，唯一确定 $H_2$，再确定 $J_2(0)$。利用 $I_\pm=J_2\pm H_2/\mu_\ast$ 就得到 (3.3)。反过来，所得矩满足 (2.4) 及这两个边值，按两流方程与角矩方程的等价性，重建的方向解满足 (2.3)。在 $0\le\tau\le\tau_b$，三个仿射式分别都是用 $[0,1]$ 内的权重把 $b_{\mathrm t}$ 与 $b_{\mathrm b}$ 作平均，故方向强度和源函数非负。由 (3.1)，非负温度唯一。$\square$

**例 3.1（由两端各自的入射确定净通量）。** 取归一化的 $b_{\mathrm t}=0$、$b_{\mathrm b}=3$、$\tau_b=2\mu_\ast$。由 (3.3) 得 $H_2=3\mu_\ast/4$，顶、中、底的 $J_2$ 分别为 $3/4,3/2,9/4$。顶部射出的强度是 $I_+(0)=3/2$，底部向下出射的强度也是 $I_-(\tau_b)=3/2$，后者恰为底部向上入射强度的一半。两端的向上强度与向下强度之差都为 $3/2$，因此净向上通量相同。

## 3.3　边界常数随角度模型改变

令顶部无入射 $b_{\mathrm t}=0$，且 $b_{\mathrm b}>0$。此时 $H_2>0$，由 (3.3) 有

$$
\frac{J_2(\tau)}{H_2}=\frac{1}{\mu_\ast}+\frac{\tau}{\mu_\ast^2}.
$$

若取 $\mu_\ast=1/\sqrt3$，以全频净向上通量定义有效温度 $\sigma_{\mathrm{SB}}\Theta_{\mathrm{eff}}^4=4\pi H_2$，结合 (3.1) 得

$$
\Theta(\tau)^4=\frac34\,\Theta_{\mathrm{eff}}^4
\left(\tau+\frac{1}{\sqrt3}\right).
\tag{3.4}
$$

这里 $1/\sqrt3$ 来自两流顶部入射条件 $I_-(0)=0$ 和方向位置 $\mu_\ast=1/\sqrt3$。

另一种常用近似是在继续使用连续角矩时规定 $K=J/3$，并在顶部假设整个向外半球有同一非零强度 $C$，而向内半球强度为零。对这个边界角分布，有

$$
J(0)=\frac12\int_0^1 C\,\mathrm d\mu=\frac C2,\qquad
H(0)=\frac12\int_0^1\mu C\,\mathrm d\mu=\frac C4.
$$

于是 $J(0)=2H$。由于 $K'=H$、$H$ 恒定，闭合给 $J'=3H$，故该模型的 $J=3H(\tau+2/3)$。把 $J=B(\Theta)$ 及相同的有效温度定义代入，就得到 $\tau+2/3$ 形式的四次温度。不过有限灰层原方向方程只给出 (3.2)，两个常数分别来自各自的角度与边界假设。[Jura，Stellar Atmospheres，第 14 讲，式 (12)–(17)](https://crossfield.ku.edu/A691_2024B/Jura_Radiation_l14.pdf)

## 习题

<div data-mb-exercise="finite-grey-slab-inward-flux">

**3.1　顶部照得更强。** 取 $\mu_\ast=1/2$、$\tau_b=2$、$b_{\mathrm t}=5$、$b_{\mathrm b}=2$。求 $H_2,J_2,I_+,I_-$，并说明净通量朝哪一侧。

</div>

<div data-mb-exercise="finite-grey-slab-thickness-limits">

**3.2　改变板层厚度。** 固定 $\mu_\ast,b_{\mathrm b},b_{\mathrm t}$，且 $b_{\mathrm b}\ne b_{\mathrm t}$。分别求 $\tau_b\downarrow0$ 时的 $H_2$ 极限，以及 $\tau_b\to\infty$ 时 $\tau_b H_2$ 的极限，并给出厚层时 $H_2$ 的主项。

</div>

<div data-mb-exercise="grey-surface-constant-temperature-depth">

**3.3　在什么深度达到有效温度？** 取顶部无入射且净通量为正。分别用 (3.4) 和正文的 $\tau+2/3$ 近似求 $\Theta(0)/\Theta_{\mathrm{eff}}$，以及 $\Theta=\Theta_{\mathrm{eff}}$ 所需的深度。说明深度结果在有限板层上还需满足什么条件。

</div>

<div data-mb-exercise="half-space-angular-boundary-ratios">

**3.4　一个向外半球的不同角分布。** 在顶部取 $I(0,\mu)=C\mu^p$（$0<\mu\le1$，$C>0$、$p\ge0$），向内入射为零。求 $J(0)/H(0)$ 和 $K(0)/J(0)$。哪个 $p$ 使表面的 $K/J$ 恰为 $1/3$？

</div>

<div data-mb-exercise="constant-source-grey-equilibrium-condition">

**3.5　均匀的温度何时能达到平衡？** 在两流灰层的辐射平衡问题中，证明 $S$ 在整个板层为常数，当且仅当两个入射强度 $b_{\mathrm t},b_{\mathrm b}$ 相同。此时求出两个方向强度和净通量。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
