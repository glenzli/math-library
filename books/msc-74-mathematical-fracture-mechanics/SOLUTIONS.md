# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

对 $w=r^{3/2}\sin(3\theta/2)$，
$$
w_r=\tfrac32\sqrt r\sin(3\theta/2),\qquad
r^{-1}w_\theta=\tfrac32\sqrt r\cos(3\theta/2).
$$
后一个分量在 $\theta=\pm\pi$ 都为零，故两面牵引为零。梯度平方为 $9r/4$。以面积元 $r\,\mathrm dr\,\mathrm d\theta$ 积分，得到
$$
E_{D_\epsilon}=\frac{\mu}{2}\frac94\,2\pi\int_0^\epsilon r^2\,\mathrm dr
=\frac{3\pi\mu}{4}\epsilon^3 .
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

角导数为 $\tfrac14r^{1/4}[-A\sin(\theta/4)+B\cos(\theta/4)]$。它在 $\pi$ 和 $-\pi$ 同时为零，等价于 $-A\sin(\pi/4)+B\cos(\pi/4)=0$ 和 $A\sin(\pi/4)+B\cos(\pi/4)=0$。两式相加消去 $A$，相减消去 $B$。正弦和余弦均非零，故 $A=B=0$；任意 $C$ 的梯度都是零，因而满足条件。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

上下两面在同一个 $r$ 的位移分别为 $A\sqrt r$ 和 $-A\sqrt r$，所以差为 $2A\sqrt r=1$。在 $\theta=0$，$e_\theta=e_y$，于是 $\sigma_{yz}=\mu A/(2\sqrt r)=2$。梯度平方为 $A^2/(4r)$，面积积分给出 $\pi\mu A^2 r/4=\pi/8$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

角导数为零使调和方程化为 $(rw')'=0$。积分两次得 $w=B+A\log r$，梯度平方为 $A^2/r^2$，且两缝面上的法向分量均为零。所问环带内的能量为
$$
\frac{\mu}{2}\,2\pi A^2\int_\delta^R\frac{\mathrm dr}{r}
=\pi\mu A^2\log(R/\delta).
$$
令 $\delta\downarrow0$，能量有限当且仅当 $A=0$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

半幂场的角导数在两面为零，均匀场 $Bx$ 的梯度与两缝面的法向垂直。记半幂场为 $w_*$，展开梯度平方得 $A^2/(4r)+B^2+2B\partial_x w_*$。由
$$
\partial_x w_*=\frac{A}{2\sqrt r}
[\cos\theta\sin(\theta/2)-\sin\theta\cos(\theta/2)]
=-\frac{A}{2\sqrt r}\sin(\theta/2)
$$
可知交叉项关于 $\theta$ 为奇函数，对称角度积分为零。半幂场贡献 $\pi\mu A^2\epsilon/4$，均匀场贡献 $\pi\mu B^2\epsilon^2/2$，两者相加即为总能量。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

此时 $\nabla w=Be_x$、$w_x=B$、$W=\mu B^2/2$，所以 $\mathcal P=-(\mu B^2/2)e_x$。圆弧法向为 $e_r$，线元为 $r\,\mathrm d\theta$。于是
$$
J_{\Gamma_r}=-\frac{\mu B^2r}{2}\int_{-\pi}^{\pi}\cos\theta\,\mathrm d\theta=0
$$
对所有 $B$ 成立。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

这个场调和，且两面角导数为零。对任意固定角度，梯度是 $r^{1/2}$ 乘以仅依赖角度的向量，故由梯度的二次表达构成的 $\mathcal P$ 含因子 $r$。再乘弧长元 $r\,\mathrm d\theta$，可写成 $J_{\Gamma_r}=r^2 c$，其中 $c$ 与 $r$ 无关。路径独立性使 $r^2c$ 对所有小半径取同一值，故 $c=0$。叠加第一章的能量计算，$\int_{D_r}W\,\mathrm dA>0$ 而方向通量 $J_{\Gamma_r}=0$。后者由 $\mathcal P$ 的各法向分量相加得到，允许符号抵消。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

对此余弦场，$w_r=B\cos(\theta/2)/(2\sqrt r)$，且
$$
w_x=\cos\theta\,w_r-\sin\theta\,r^{-1}w_\theta
=\frac{B}{2\sqrt r}\cos(\theta/2).
$$
由 $|\nabla w|^2=B^2/(4r)$ 和 $2\cos^2(\theta/2)=1+\cos\theta$，得到
$$
\mathcal P\cdot e_r=\frac{\mu B^2}{8r}[\cos\theta-2\cos^2(\theta/2)]
=-\frac{\mu B^2}{8r},\qquad J_{\Gamma_r}=-\frac{\pi\mu B^2}{4}.
$$
两面上 $w_\theta=-B\sqrt r\sin(\theta/2)/2$ 的极限都在 $B\ne0$ 时非零，故两处自由牵引条件都失败。这个例子的 $J$ 仍为常数，因为两面上乘在法向导数前的 $w_x$ 恰为零。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

将乘积求导写开可得
$$
\operatorname{div}\mathcal P
=\mu\nabla w\cdot\nabla w_x-\mu(\nabla w_x\cdot\nabla w+w_x\Delta w)
=-\mu w_x f .
$$
对 $w=x^2$，$w_x=2x$、$\Delta w=2$、$\mathcal P=-2\mu x^2 e_x$，故直接取散度得到 $-4\mu x$，与右式吻合。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

半幂梯度在弧上为 $O(r^{-1/2})$。将 $\mathcal P(w_*+v)$ 展开并减去 $\mathcal P(w_*)$，交叉项与平方项分别为 $O(r^{-1/2-\beta})$ 和 $O(r^{-2\beta})$。乘弧长后，通量误差为 $O(r^{1/2-\beta})+O(r^{1-2\beta})$，当 $\beta<1/2$ 时趋于零。正前方剪应力乘 $\sqrt{2\pi r}$ 后的误差也是 $O(r^{1/2-\beta})$。调和且自由面无牵引仍给出路径独立性，故弧上的极限决定共同的 $J$。当 $\beta=1/2$，取 $v=w_*$ 且 $A\ne0$。新场仍满足调和与自由面条件，$K_{\mathrm{III}}$ 相对于原场加倍，$J$ 变为四倍，故二者都可能偏离原场的数值。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

Jacobian 矩阵为
$$
DF_\epsilon=\begin{pmatrix}1+\epsilon\eta_x&\epsilon\eta_y\\0&1\end{pmatrix}.
$$
在 $y=0$ 上，第一坐标严格递增，因为 $|\epsilon|\|\eta_x\|_\infty<1$。由 $\eta(\ell,0)=0$ 和 $\eta(0,0)=1$，两个端点的像是 $\ell$ 和 $\epsilon$，连续严格单调性给出像为 $[\ell,\epsilon]$。当 $\ell<\epsilon<0$，区间朝原来的左端缩短，端点的左右次序保持不变。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

这里 $DV=\begin{pmatrix}0&0\\ k&0\end{pmatrix}$，散度为零。故
$$
B'_0=-DV-DV^T=\begin{pmatrix}0&-k\\ -k&0\end{pmatrix},
\qquad \frac{\mu}{2}p^TB'_0p=-\mu k p_xp_y.
$$
对固定的非零 $k$，符号由 $p_xp_y$ 与 $k$ 的符号共同决定。只要一个梯度分量或 $k$ 为零，密度就为零。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

能量可配方为
$$
\tfrac12(1+2\epsilon kt+t^2)
=\tfrac12(t+\epsilon k)^2+\tfrac12(1-\epsilon^2 k^2).
$$
因此唯一极小向量为 $(1,-\epsilon k)$，最小值为 $(1-\epsilon^2 k^2)/2$。用旧向量 $(1,0)$ 得到能量 $1/2$，高出 $\epsilon^2k^2/2$。固定 $k\ne0$ 时这是二阶差；若 $k=0$，差恒为零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

令 $\psi=\eta_1-\eta_2$。两项积分之差只涉及环带，等于 $\int\operatorname{div}(\psi\mathcal P)\,\mathrm dA$，因为 $\operatorname{div}\mathcal P=0$。边界通量在两个圆上因 $\psi=0$ 而消失，在两段缝面上因 $\mathcal P\cdot n=0$ 而消失。散度定理给出差为零，缝面上不必要求 $\psi$ 取零值。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

半幂场的通量为 $J=\pi\mu A^2/4=\pi\cdot3\cdot(4/\pi)/4=3$。由推论 3.2，$G=3$、$m'(0)=-3$。因此
$$
m(\epsilon)=m(0)-3\epsilon+o(|\epsilon|).
$$

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

固定 $\Delta=PC(a_*)$ 给出 $G_\Delta(a)=G_P(a)[C(a_*)/C(a)]^2$。在 $a_*$ 处，括号平方等于 $1$，其导数为 $-2C'(a_*)/C(a_*)$。乘积求导并代入 $G_P(a_*)=P^2C'(a_*)/2$，得到
$$
G_\Delta'(a_*)=G_P'(a_*)-\frac{P^2[C'(a_*)]^2}{C(a_*)}.
$$
因 $C(a_*)>0$，两个导数相等当且仅当 $P=0$ 或 $C'(a_*)=0$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

在力控制下，$G_P=P_*^2c_1/2=\Gamma_0$ 与 $a$ 无关。故 $F_P'(a)=0$，任意前进到 $a>a_*$ 的总能量都相等。位移控制下
$$
G_\Delta(a)=\Gamma_0\left[\frac{C(a_*)}{C(a)}\right]^2 .
$$
因为 $c_1>0$，对 $a>a_*$ 有 $G_\Delta(a)<\Gamma_0$。在 $[a_*,a]$ 积分 $F_\Delta'=\Gamma_0-G_\Delta$，得 $F_\Delta(a)>F_\Delta(a_*)$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

代入释放率公式得到
$$
G_\Delta(a)=\frac{4a}{(3+a^2)^2},\qquad
G_\Delta'(a)=\frac{12(1-a^2)}{(3+a^2)^3}.
$$
因此函数在 $[0,1]$ 严格上升，在 $[1,\infty)$ 严格下降。$a=0$ 时取零，且 $a\to\infty$ 时趋于零，所以唯一最大值位于 $a=1$，其值为 $1/4$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

令 $h=a-a_*$。因为 $\Pi_\pm(a_*+h)-\Pi_\pm(a_*)=-\Gamma_0h\pm h^3$，有 $G_\pm(a_*+h)=\Gamma_0\mp3h^2$。于是 $F_\pm'(a_*)=\Gamma_0-G_\pm(a_*)=0$，且 $F_\pm''(a_*)=-G_\pm'(a_*)=0$。同时 $F_\pm(a_*+h)-F_\pm(a_*)=\pm h^3$。充分小的 $h>0$ 在加号模型中严格增能，在减号模型中严格降能。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

此时 $G_P=P^2c_1/2$，故 $F'(a)=\Gamma_0+ka-P^2c_1/2$。令 $b=(P^2c_1/2-\Gamma_0)/k$。导数是 $k(a-b)$，即能量差由严格凸的二次函数 $\tfrac{k}{2}(a-b)^2$ 给出。若 $a_0<b<a_1$，极小点是 $b$。若 $b\le a_0$，能量从 $a_0$ 向右严格上升，唯一极小点是 $a_0$。若 $b\ge a_1$，能量从左侧向 $a_1$ 严格下降，唯一极小点是 $a_1$。两种端点相等情形也由同一个严格凸二次式唯一决定。

</div>
