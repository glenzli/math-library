# 第二十四章　声管允许振动，却不让每一种横向图案走远

同一段直声管里，声压既可以在整个截面上一起起落，也可以一侧偏高、另一侧偏低。后一种图案本身并不违反刚壁条件，但要把它长期带向前方，还必须有足够高的频率。低于相应截止时，入口仍可激出这个图案，截面却越往里越静。本章用压力和速度一起核对：有非零声压、非零速度，为什么仍可能没有平均的纵向功率。

## 24.1　先把截面的振型从纵向运动分开

取截面 $D=(0,b)\times(0,h)$ 的直管，轴向坐标为 $x$，流体密度 $\rho>0$、声速 $c>0$ 均为常数，侧壁刚性无耗。沿用第三章的时间约定，把实声压写作 $\operatorname{Re}(P e^{\mathrm i\omega t})$，其中 $\omega>0$。线性方程给
$$
P_{xx}+\Delta_\perp P+(\omega/c)^2P=0,\qquad
\partial_nP=0\quad\text{在侧壁上}.
$$
若取截面 Neumann 特征函数的正交归一基 $\phi_j$（乘积余弦），则 $-\Delta_\perp\phi_j=\lambda_j\phi_j$。在矩形中可用两个非负整数 $m,n$ 标记，
$$
\lambda_{mn}=(m\pi/b)^2+(n\pi/h)^2 .
$$
这里把指数 $j$ 也用于有重数的各个正交振型。对有限模态叠加，写 $P(x,\cdot)=\sum_j p_j(x)\phi_j$，正交投影给
$$
p_j''+q_j^2p_j=0,\qquad q_j^2=(\omega/c)^2-\lambda_j .
\tag{24.1}
$$
第 $j$ 个振型的截止频率是 $\omega_j=c\sqrt{\lambda_j}$；常数振型的阈值为零。

## 24.2　半无限管中的出射条件

设声场在 $x\ge0$，没有从 $x=+\infty$ 来的波。若 $\omega>\omega_j$，取 $q_j>0$，离开入口往右传播的一支为 $p_j(x)=a_j e^{-\mathrm i q_jx}$；实相位为 $\omega t-q_jx$。若 $\omega<\omega_j$，令 $\kappa_j=\sqrt{\lambda_j-(\omega/c)^2}>0$，取 $q_j=-\mathrm i\kappa_j$，则同一个指数记号给衰减支 $p_j(x)=a_je^{-\kappa_jx}$。增长支在半无限管上有界性失败，应去掉。恰在截止时，方程变成 $p_j''=0$，要求有界时只保留常数支，和从两侧取 $q_j\to0$ 的极限一致。

这个选择将入口压力 $a_j$ 映到沿 $+x$ 的入口导数 $-\mathrm i q_j a_j$。由线性 Euler 关系，纵向速度的复幅是 $U_x=\mathrm i P_x/(\rho\omega)$。所以出射模态的纵向速度和压力之比，也就是其导纳，为
$$
Y_j=\frac{q_j}{\rho\omega}.
\tag{24.2}
$$
传播支的导纳为正实数，衰减支的导纳纯虚。仅凭速度的模长不能把这两种响应当作同一种输运。

## 24.3　压力和速度的相位决定有没有平均功率

截面上的周期平均功率是 $\frac12\operatorname{Re}\int_D P\overline{U_x}\,dA$。对上述出射解，截面正交性消掉不同模式的交叉项，所以
$$
\overline{\mathcal P}(x)=
\frac{1}{2\rho\omega}\sum_{j:\,\omega>\omega_j} q_j|a_j|^2 .
\tag{24.3}
$$
传播支的幅值不衰减，贡献正向功率；衰减支虽有声压和速度，二者却差四分之一周期，其乘积的周期平均为零。截止时常数支的纵向速度为零。这个结论针对只有一支出射或衰减波的半无限管；在有限段里，两支指数同时存在时要先相加再算功率。

在传播区还可用 $\omega=c\sqrt{q_j^2+\lambda_j}$ 读出群速度
$$
v_g=\frac{d\omega}{dq_j}=\frac{c^2q_j}{\omega}.
\tag{24.4}
$$
它在接近非零截止时趋于零，尽管相速度 $\omega/q_j$ 却变大。相速度说的是等相位的位置怎样移动，不是说一份新声能以该速度穿过声管。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1（两种横向图案可以同频截止）。** 令 $b=2h$，求最先出现的两个不同的正截止频率，列出它们各自对应的模式指标。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2（频率高过截止一点以后）。** 设 $\lambda_j>0$，取 $\omega=(\sqrt5/2)c\sqrt{\lambda_j}$。求纵向波数、相速度和群速度，核对两种速度的乘积。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3（衰减一半不等于能流减少一半）。** 某阶在截止下的衰减率为 $\kappa>0$。求声压幅度变为入口一半时的 $x$，并计算此模式在该截面的平均功率。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4（两张截面图叠在一起）。** 有一个传播模式的入口幅值为 $a$、纵向波数为 $q>0$，另有一个衰减模式的入口幅值为 $b$。不直接引用 (24.3)，从截面上的 $P,U_x$ 展开并核对总平均功率。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5（平方根怎样开始）。** 对非零截止频率 $\omega_j$，令 $\omega=\omega_j+\epsilon$、$\epsilon\downarrow0$。求正向 $q_j$ 与 $v_g$ 的首阶量，并说明恰在截止点时应保留哪一个有界纵向解。

</div>
