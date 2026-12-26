# 习题解答

## 第一章

<div data-mb-solution="roomair-01-affine-answer" data-mb-for="roomair-01-affine">

**1.1** $v=(a,b)$，$\rho=\rho_\star e^{-(a^2+b^2)/(2c^2)}$，则
$$
A=\begin{pmatrix}1-a^2/c^2&-ab/c^2\\-ab/c^2&1-b^2/c^2\end{pmatrix}.
$$
速度和密度均为常数，质量通量的散度为零，压强梯度及速度空间导数均为零，满足两条方程。势的 Hessian 亦为零，故直接代入拟线性方程也为零。

</div>

<div data-mb-solution="roomair-01-eigen-answer" data-mb-for="roomair-01-eigen">

**1.2** $A(v)v=v-v(v^{\mathsf T}v)/c^2=(1-|v|^2/c^2)v$。对非零 $\xi\perp v$，有 $A(v)\xi=\xi$。两方向特征值分别为 $1-|v|^2/c^2$ 和 $1$。当 $v=0$，矩阵为 $I_2$，所有非零方向均为特征方向，唯一特征值 $1$ 具有重数二，不需要指定与零向量平行的方向。

</div>

<div data-mb-solution="roomair-01-expansion-answer" data-mb-for="roomair-01-expansion">

**1.3** 因 $e^{-r}-(1-r)=\int_0^r(1-e^{-s})\,ds$，又由正文 $0\le1-e^{-s}\le s$ 对 $s\ge0$ 成立，得到 $0\le e^{-r}-(1-r)\le r^2/2$。故
$$
\frac{\rho}{\rho_\star}=1-\frac{|v|^2}{2c^2}+R,\qquad
0\le R\le\frac{|v|^4}{8c^4}.
$$
第二项是速度比的二次项，余项由速度比的四次项控制；这是低速模型的明确误差界。

</div>

<div data-mb-solution="roomair-01-direction-answer" data-mb-for="roomair-01-direction">

**1.4** 速度大小 $|v|=c/20$，沿它的单位方向 $\xi_1$ 二次型为 $1-1/400=399/400$；垂直的 $\xi_2$ 二次型为 $1$。水平方向与速度的内积为 $3c/100$，二次型为 $1-9/10000=9991/10000$，处于 $399/400$ 与 $1$ 之间。这里取 $\delta=1/20$ 就能验证定理；使用更宽的 $\delta=1/10$ 同样成立。

</div>

<div data-mb-solution="roomair-01-not-additive-answer" data-mb-for="roomair-01-not-additive">

**1.5** 速度与 Hessian 为
$$
v=(W+\epsilon y,\epsilon x),\quad
D^2\phi=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix}.
$$
其 Laplacian 为零，而 $v^{\mathsf T}D^2\phi\,v=2\epsilon(W+\epsilon y)\epsilon x$。因此
$$
A(v):D^2\phi=-\frac{2\epsilon^2x(W+\epsilon y)}{c^2}.
$$
原点以及 $(0,h)$ 处的值为零，$(h,0)$ 处为 $-2\epsilon^2hW/c^2$，当 $h\ne0$ 时非零。故虽势函数是两个调和函数的和，却不在这个小域上满足拟线性方程。由速度连续及原点严格低速，可选择足够小的邻域保持速度限制。

</div>

## 第二章

<div data-mb-solution="roomair-02-flux-answer" data-mb-for="roomair-02-flux">

**2.1** 通量导数矩阵为
$$
DJ(v)=e^{-V^2/(2c^2)}
\begin{pmatrix}1&0\\0&1-V^2/c^2\end{pmatrix}.
$$
水平向量乘常数 $e^{-V^2/(2c^2)}$，竖直向量乘常数 $e^{-V^2/(2c^2)}(1-V^2/c^2)$，两者均正。$V=0$ 时二方向系数一样。

</div>

<div data-mb-solution="roomair-02-zero-frequency-answer" data-mb-for="roomair-02-zero-frequency">

**2.2** 边值都是零频，所以 $u_0(y)=2+2y/H$，其他模态为零。解的梯度为 $(0,2/H)$，因此
$$
\mathscr J(\psi)=\frac12(LH)(2/H)^2=\frac{2L}{H}.
$$
（数值按给定的势单位。）没有 $x$ 方向导数，故结果与 $\theta$ 无关。

</div>

<div data-mb-solution="roomair-02-cosh-answer" data-mb-for="roomair-02-cosh">

**2.3** 对所给函数求两次横向与竖向导数，得 $\psi_{xx}=-(2\pi/L)^2\psi$、$\psi_{yy}=\zeta^2\psi$，所以它满足线性化方程。在 $y=0,H$ 的双曲余弦因子均为一，满足边值条件。由定理 2.2 唯一性它就是所求解。中间线振幅为 $1/\cosh(\zeta H/2)<1$，因为 $\zeta H/2>0$。这也可以直接由两个边值双曲正弦权重相加并使用 $\sinh(2z)=2\sinh z\cosh z$ 得到。

</div>

<div data-mb-solution="roomair-02-energy-answer" data-mb-for="roomair-02-energy">

**2.4** $w_x=-\sin(\pi y)\sin x$、$w_y=\pi\cos(\pi y)\cos x$。在 $x\in[0,2\pi]$ 上正弦平方、余弦平方积分均为 $\pi$，在 $y\in[0,1]$ 上相应积分均为 $1/2$。故
$$
\mathscr J(w)=\frac12\left(\frac{\pi}{2}+\frac{\pi^3}{2}\right)
=\frac{\pi(1+\pi^2)}4 .
$$
$w$ 同时两边为零，所以 $\psi+w$ 与任意原线性解 $\psi$ 具有相同边值。命题 2.3 给出它的梯度能量恰增加 $\pi(1+\pi^2)/4$。这里 $\psi+w$ 不再是同边值问题的解，因为能量严格增加。

</div>

<div data-mb-solution="roomair-02-shift-answer" data-mb-for="roomair-02-shift">

**2.5** 两条边都加常数时，$\psi+C$ 满足原方程和新边界，唯一性使它成为新解；空间导数保持不变，所以能量不变。只修改下边时，变化量满足线性化方程、下边值 $C$、上边值零。定理 2.2 的零频解为 $C(1-y/H)$，所以新解等于 $\psi+C(1-y/H)$。其梯度较原值增加 $(0,-C/H)$，由 $C\ne0$ 知梯度并未保持原值。

</div>
