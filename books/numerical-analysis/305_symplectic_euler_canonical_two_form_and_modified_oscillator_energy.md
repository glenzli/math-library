# 第三百零五章 辛 Euler：保持正则辛形式与谐振子修正能量

对于耗散方程，我们常要求数值时间推进不把初值扰动放大。但哈密顿系统的精确流不应仅仅衰减：振子可以永远运动，且相空间中不同轨道之间有由动力学保持的几何关系。如果直接使用显式 Euler，即使每一步误差很小，能量也可能逐步增长。本章从最简单的可分离哈密顿量出发，建立保持正则辛形式的两个子流，证明辛 Euler 的几何保持性质，并通过谐振子的精确修正二次型解释为何某些一阶方法反而适合长时间计算。

## 305.1 正则辛形式及可分离 Hamilton 系统

设 $q,p\in\mathbb R^d$ 分别表示位置及正则动量，$M$ 是对称正定质量矩阵。考虑可分离 Hamilton 函数

$$
H(q,p)=\tfrac12 p^\top M^{-1}p+V(q),
$$

其中 $V$ 至少二次连续可微，运动方程为

$$
q'=M^{-1}p,\qquad p'=-\nabla V(q).
$$

沿真实解，$\mathrm dH/\mathrm dt=\langle \nabla V,M^{-1}p\rangle+\langle M^{-1}p,-\nabla V\rangle=0$。另一项重要性质不是单个轨道的能量，而是微分映射对切向量成对计算的双线性形式的保持。令

$$
\Omega=\begin{pmatrix}0&I\\-I&0\end{pmatrix},
\qquad
\omega((a,b),(c,d))=a^\top d-b^\top c.
$$

在正则坐标中，连续可微映射 $S$ 是辛的，若其微分满足

$$
DS(z)^\top\Omega DS(z)=\Omega.
$$

这是保持 $\omega$ 的精确定义。由于 $\Omega$ 非退化，满足该恒等式的微分必可逆。复合两个辛映射时，链式法则与两个矩阵恒等式直接推出复合映射也辛。能量保持与辛性是不同的条件；后面将由显式二次型反例看出辛映射不必精确保存原 Hamilton 函数。

## 305.2 漂移、冲量及辛 Euler 一步

将动能和势能分别视为 Hamilton 函数，两个真实子流分别是

$$
D_h(q,p)=(q+hM^{-1}p,p),\qquad
K_h(q,p)=(q,p-h\nabla V(q)).
$$

前者只更新位置，后者只更新动量。这两个映射可直接计算任意实数步长，且 $D_h^{-1}=D_{-h}$、$K_h^{-1}=K_{-h}$。直接求导得

$$
DD_h=\begin{pmatrix}I&hM^{-1}\\0&I\end{pmatrix},
\qquad
DK_h=\begin{pmatrix}I&0\\-hV''(q)&I\end{pmatrix}.
$$

因为 $M^{-1}$ 与 $V''(q)$ 均对称，分别作块矩阵乘法即有

$$
(DD_h)^\top\Omega DD_h=\Omega,\qquad
(DK_h)^\top\Omega DK_h=\Omega.
$$

所以两个子流均为辛映射，组合 $S_h=D_h\circ K_h$ 亦辛。其具体递推为

$$
\boxed{
p_{n+1}=p_n-h\nabla V(q_n),\qquad
q_{n+1}=q_n+hM^{-1}p_{n+1}.
}
$$

这通常称为先更新动量的辛 Euler 格式。另一种顺序 $\bar S_h=K_h\circ D_h$ 同样辛；它与前一格式的关系是 $S_h^{-1}=\bar S_{-h}$，一般不等于 $S_{-h}$。与之对比，普通显式 Euler 使用 $q_{n+1}=q_n+hM^{-1}p_n$，同时用旧位置推进动量，因此不是上面两个精确子流的复合。

若在固定真解区间及相关离散状态中 $V$ 的梯度 Lipschitz，解的二阶时间导数有界，则辛 Euler 的局部状态误差为 $O(h^2)$：首先动量更新与精确 Taylor 一阶式一致，随后位置使用新动量，比用旧动量多出 $-h^2M^{-1}\nabla V(q)$，其范数在相关有界区域内为 $O(h^2)$。两子流的全状态欧氏 Lipschitz 常数分别不超过 $1+|h|\|M^{-1}\|$、$1+|h|L_V$（$L_V$ 为梯度的 Lipschitz 常数），相乘至多 $e^{|h|(\|M^{-1}\|+L_V)}$。故在固定有限时间、均匀常数及离散状态均位于所需区域的条件下，一阶局部一致性和这项稳定性给出一阶全局误差。辛性本身并不能替代一致性证明。

## 305.3 谐振子的修正二次型

取一个自由度，$M=1,V(q)=\omega_0^2 q^2/2$，$\omega_0>0$。为统一量纲，令 $x=\omega_0q$、$y=p$、$\alpha=h\omega_0$，此时原能量为 $H=(x^2+y^2)/2$。先更新动量的辛 Euler 化为

$$
y_+=y-\alpha x,\qquad
x_+=x+\alpha y_+,\qquad
\begin{pmatrix}x_+\\y_+\end{pmatrix}
=B_\alpha\begin{pmatrix}x\\y\end{pmatrix},
$$

$$
B_\alpha=\begin{pmatrix}1-\alpha^2&\alpha\\-\alpha&1\end{pmatrix}.
$$

缩放的目的是计算能量，不是把 $(x,y)$ 当作新的标准正则坐标。定义修正二次型

$$
\widetilde H_\alpha(x,y)=\tfrac12(x^2+y^2-\alpha xy).
$$

通过矩阵乘法可以核对

$$
B_\alpha^\top G_\alpha B_\alpha=G_\alpha,\qquad
G_\alpha=\begin{pmatrix}1&-\alpha/2\\-\alpha/2&1\end{pmatrix}.
$$

所以对于固定步长且准确实数代数运算，所有步的 $\widetilde H_\alpha$ 都完全相同。只要 $|\alpha|<2$，矩阵 $G_\alpha$ 的两个特征值 $1\pm\alpha/2$ 皆正，有严格的能量比较

$$
(1-|\alpha|/2)H\le\widetilde H_\alpha
\le(1+|\alpha|/2)H.
$$

由此，令 $a=|\alpha|/2<1$，经任意次数的精确辛 Euler 更新后都有

$$
\frac{1-a}{1+a}H_0\le H_n\le\frac{1+a}{1-a}H_0,
\qquad |H_n-H_0|\le\frac{2a}{1-a}H_0.
$$

尽管一般不保持原能量，这个固定步长振子的相对能量误差对步数一致有界，且对于固定 $\omega_0$ 是 $O(h)$。这里得到的是能量界，并非任意终止时间的轨道相位误差界；即便轨道长期保持在近似能量椭圆上，振动相位仍可能随时间偏移。

## 305.4 临界步长、反例与数值实现

辛矩阵 $B_\alpha$ 的行列式为1，迹为 $2-\alpha^2$。当 $|\alpha|>2$ 时，迹小于 $-2$，故其两个实特征值互为倒数，其中一个模大于1；选择相应非零特征向量为初态，轨道指数增长。$|\alpha|=2$ 时，两重特征值为 $-1$，但 $B_\alpha\ne-I$，且 $(B_\alpha+I)^2=0$，所以存在沿广义特征向量线性增长的状态。辛性绝不意味着无条件稳定。

普通显式 Euler 在同一振子中的更新矩阵为

$$
E_\alpha=\begin{pmatrix}1&\alpha\\-\alpha&1\end{pmatrix},\qquad
E_\alpha^\top E_\alpha=(1+\alpha^2)I.
$$

因此精确代数中 $H_n=(1+\alpha^2)^nH_0$，只要 $\alpha\ne0$ 且初能量非零，就会无限增长。这是固定时间一阶收敛不能保证长时间能量行为的一个明确例子。

实际输出由于舍入或不准确力计算，可能不是精确 $B_\alpha z_n$。若记实际残差 $r_n=z_{n+1}-B_\alpha z_n$，并假定 $|\alpha|<2$，则 $G_\alpha$ 给出正定范数 $\|z\|_G=(z^\top G_\alpha z)^{1/2}$。利用 $B_\alpha$ 是该范数的等距映射，

$$
\left|\|z_{n+1}\|_G-\|z_n\|_G\right|\le\|r_n\|_G.
$$

对步数求和，修正能量平方根的变化不超过 $\sum_n\|r_n\|_G/\sqrt2$。这项实现误差需要另外计入，不能将精确代数的不变量不加调整地当作浮点运算的无条件保证。

## 习题

<div data-mb-exercise="ch305-ex01">

设 $R$ 是对称矩阵，证明线性映射 $(q,p)\mapsto(q+Rp,p)$ 保持正则辛形式；若不假设 $R$ 对称，证明保持此形式确实要求 $R=R^\top$。

</div>

<div data-mb-exercise="ch305-ex02">

给定 $M=1,V(q)=q^2/2$，初态 $(q,p)=(1,0)$，步长 $h=1/2$。计算先更新动量的辛 Euler 一步及原能量，验证修正能量严格保持而原能量改变。

</div>

<div data-mb-exercise="ch305-ex03">

固定 $\alpha=1/2$，初态能量为 $H_0=3$。用本章的正定修正型比较求所有步的能量下界、上界与绝对误差界。

</div>

<div data-mb-exercise="ch305-ex04">

对于 $\alpha=2$，从 $(x_0,y_0)=(1,0)$ 出发写出辛 Euler 的第 $n$ 步闭式，并证明其原能量无界。

</div>

<div data-mb-exercise="ch305-ex05">

在 $|\alpha|<2$ 的固定步长振子中，若 $\|z_0\|_G=2$、每步实际更新残差 $\|r_n\|_G\le10^{-5}$，经过1000步后，求修正能量与初始修正能量的差的一个可靠上界。

</div>

[本章习题解答](SOLUTIONS.md#第三百零五章)
