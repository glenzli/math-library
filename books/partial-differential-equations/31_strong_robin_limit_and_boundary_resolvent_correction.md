# 第三十一章　边界越绑越紧，距离零边值还差哪一项

当 Robin 系数很大时，边界温度被拉向零，内部的解逐渐接近 Dirichlet 解。可是直接把迹写成零，就看不出来剩余误差由哪些边界区域传回内部。把这份误差另取作齐次方程的解，就能在边界上先算一遍，再把结果延拓回去。这不仅给误差的阶，也能读出单个特征值距其 Dirichlet 极限的首项。

## 31.1 Dirichlet 余量可以完全写在边界上

设 $\Omega$ 为有界光滑区域，$\Gamma=\partial\Omega$。记 $R_\alpha=(-\Delta_\alpha+1)^{-1}$，条件是 $\partial_n u+\alpha\gamma u=0$，$\alpha>0$ 为常数；$R_D$ 是对应 Dirichlet 预解。平移量一使所有问题强制。把边界值 $g\in H^{1/2}(\Gamma)$ 的 $(-\Delta+1)$-调和延拓记为 $Pg$。令 $\Lambda g=\partial_n Pg$ 为本章的 Dirichlet-to-Neumann 算子，注意它对应的是带一的方程，而不是纯 Laplace。其正自伴实现可由边界的闭二次型
$$
 {\mathfrak q}(g,h)
 =\int_\Omega(\nabla Pg\cdot\nabla Ph+Pg\,Ph),\qquad
 g,h\in H^{1/2}(\Gamma)
 \tag{31.1}
$$
得到：迹估计给下界、$H^1$ 有界延拓与齐次解的最小能量给上界，所以其型范数与 $H^{1/2}(\Gamma)$ 等价。

对 $f\in L^2(\Omega)$，光滑边界的椭圆正则性给 $R_D f\in H^2(\Omega)$，其外法导数属于 $H^{1/2}(\Gamma)$，且范数由 $\|f\|_2$ 控制。用 Green 公式，由 $R_D f$ 具零迹及 $Pg$ 齐次，得到
$$
 \langle f,Pg\rangle_{L^2(\Omega)}
      =-\langle\partial_n R_D f,g\rangle_{L^2(\Gamma)} .
 \tag{31.2}
$$
因此 $P$ 延拓为 $L^2(\Gamma)\to L^2(\Omega)$ 的有界算子，$P^*f=-\partial_n R_D f$。特别地，$\|\Lambda^{1/2}P^*f\|_2\le C\|f\|_2$。

**定理 31.1（强 Robin 边界预解公式）。** 在 $L^2(\Omega)$ 上，
$$
 R_\alpha-R_D=P(\Lambda+\alpha I)^{-1}P^*,\qquad
 0\le \alpha^{-1}PP^*-(R_\alpha-R_D)
      \le C\alpha^{-2}I .
 \tag{31.3}
$$

**证明。** 对同一右侧，令 $w=R_\alpha f-R_D f$。它满足 $(-\Delta+1)w=0$，故 $w=Pg$，其中 $g=\gamma w=\gamma R_\alpha f$。Robin 边界式给 $(\Lambda+\alpha I)g=-\partial_nR_D f=P^*f$，先在弱迹意义下成立，由边界闭二次型唯一性读出边界预解。于是得第一式。对每个边界谱值 $s\ge0$，
$$
 0\le \alpha^{-1}-(\alpha+s)^{-1}
       =\frac{s}{\alpha(\alpha+s)}\le \frac{s}{\alpha^2}.
$$
谱定理对 $P^* f$ 使用此式，再以 $\Lambda^{1/2}P^*$ 的映射界控制最后的二次型，即为第二式。$\square$

特别地，$R_\alpha-R_D$ 正且 $\alpha(R_\alpha-R_D)$ 在算子范数下趋于 $PP^*$；$P$ 不为零，所以阶 $\alpha^{-1}$ 不能整体改小。该结论不是说 $\alpha(\Lambda+\alpha I)^{-1}$ 自己在整个边界 $L^2$ 上按算子范数接近恒等：若 $\Lambda$ 谱无界，差的上确界始终是一。是两侧的延拓与法导数正则性把高边界频率压低，才给内部预解的统一误差。

## 31.2 简单特征值的偏差来自极限模态的法导数

若归一化的 Dirichlet 模态满足 $-\Delta_D u=\lambda_Du$，且 $\lambda_D$ 是简单值，则 $R_D$ 的倒数谱值 $(1+\lambda_D)^{-1}$ 也简单。从 (31.3) 得相应 Robin 预解特征值的展开
$$
 \mu_\alpha=\frac1{1+\lambda_D}
     +\alpha^{-1}\|P^*u\|_{L^2(\Gamma)}^2+O(\alpha^{-2}).
$$
理由是算子范数的 $O(\alpha^{-1})$ 扰动使孤立简单根的谱投影移动 $O(\alpha^{-1})$，由此得到单位本征向量 $u_\alpha=u+O(\alpha^{-1})$。把两个特征方程对 $u$ 作内积，再除以 $\langle u,u_\alpha\rangle$，所得一阶修正正是 $\langle u,PP^*u\rangle$。由于 $P^*u=-(1+\lambda_D)^{-1}\partial_nu$，取倒数换回 Laplace 特征值便得到
$$
 \lambda_\alpha
   =\lambda_D-\frac{\|\partial_nu\|_{L^2(\Gamma)}^2}{\alpha}
      +O(\alpha^{-2}).
 \tag{31.4}
$$
它从下方趋近 Dirichlet 值，方向与边界约束越来越紧的一般极小极大比较相符。重特征值要在极限本征空间上对法向导数的 Gram 矩阵一起对角化，本式不能对任意挑出的模态逐一引用。更一般的预解及谱展开可对照 [Belgacem、BelHadjAli、BenAmor 与 Thabet](https://arxiv.org/abs/1511.06086)。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　边界谱的单调性传到内部。** 证明 $0\le R_{\alpha_2}-R_D\le R_{\alpha_1}-R_D$（$0<\alpha_1<\alpha_2$），并由 (31.3) 证明 $\alpha\|R_\alpha-R_D\|$ 收敛到严格正的量。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　区间把边界预解缩成二乘二。** 在 $(-R,R)$、边界用两端计数测度，求 $\Lambda$ 的两个特征方向、对应特征值和 $\|R_\alpha-R_D\|$。可先写出两端同号与反号的齐次延拓。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　单位源的校正真的从边上回来。** 在 $(-R,R)$ 对 $f=1$ 求 $R_D f$ 与 $w=(R_\alpha-R_D)f$；用边界方程求 $w$，并检验 $\alpha w$ 的极限就是 $PP^*f$。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　用区间的一阶根偏移核对公式 (31.4)。** 对相同区间的偶基态，令 $k_D=\pi/(2R)$，证明从 $k\tan(kR)=\alpha$ 可得 $k^2=k_D^2-2k_D^2/(R\alpha)+O(\alpha^{-2})$，再独立用归一 Dirichlet 波形算边界平方。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　边界各段的约束不一样强。** 改用 $\partial_nu+\alpha b\,\gamma u=0$，其中 $b$ 光滑且 $b\ge c>0$。将边界方程用 $b^{-1/2}$ 对称化，求预解差的首项，及简单 Dirichlet 值的对应首项。

</div>
