# 习题解答

## 第一章　流映射的变分与有限时间伸长

<div data-mb-solution="sol-lfd-01-diagonal-area" data-mb-for="lfd-01-diagonal-area">

**1.1** 令 $\tau=t-s$。沿两个坐标分别解得 $\Phi_{t,s}(a)=(e^{\alpha\tau}a_1,e^{\beta\tau}a_2)$，所以

$$
F=\operatorname{diag}(e^{\alpha\tau},e^{\beta\tau}),\qquad
\det F=e^{(\alpha+\beta)\tau}.
$$

最大伸长率为 $\max\{e^{\alpha\tau},e^{\beta\tau}\}$。对每个 $\tau>0$，保持面积当且仅当 $\alpha+\beta=0$，这也正是散度为零的条件。

</div>

<div data-mb-solution="sol-lfd-01-rigid-rotation" data-mb-for="lfd-01-rigid-rotation">

**1.2** 记 $\Theta=\int_s^t b(r)\,dr$，令

$$
R(\Theta)=\begin{pmatrix}\cos\Theta&-\sin\Theta\\
                          \sin\Theta&\cos\Theta\end{pmatrix}.
$$

对 $\Phi_{t,s}(a)=R(\Theta)a$ 求时间导数可核对它满足原方程与初值。因此 $F=R(\Theta)$，$C=R(\Theta)^{\mathsf T}R(\Theta)=I$。所有方向长度均保持，故对每个 $t>s$，最大有限时间 Lyapunov 指数为零，旋转角的大小不改变这个结论。

</div>

<div data-mb-solution="sol-lfd-01-vertical-shear" data-mb-for="lfd-01-vertical-shear">

**1.3** 写 $g=\gamma(t-s)$，流映射为 $(a_1,a_2)\mapsto(a_1,a_2+ga_1)$。于是

$$
F=\begin{pmatrix}1&0\\g&1\end{pmatrix},\qquad
C=\begin{pmatrix}1+g^2&g\\g&1\end{pmatrix}.
$$

$C$ 的迹为 $2+g^2$，行列式为一，与正文水平剪切的 $C$ 相同。因此最大特征值与最大伸长率也相同。水平单位向量变成 $(1,g)^{\mathsf T}$，长度是 $\sqrt{1+g^2}$。竖直的 $(0,1)^{\mathsf T}$ 保持不变，长度是一。

</div>

<div data-mb-solution="sol-lfd-01-signed-strain" data-mb-for="lfd-01-signed-strain">

**1.4** $F=\operatorname{diag}(e^I,e^{-I})$，所以 $\|F\|=e^{|I|}$，$\Lambda=|I|/(t-s)$。若 $b(t)=\cos(2\pi t)$，在 $[0,1/4]$ 上 $I=1/(2\pi)$，故 $\Lambda=2/\pi$。在 $[0,1]$ 上积分 $I=0$，故 $\Lambda=0$。第一个四分之一周期中的拉伸在整个周期中被后续的反向变化抵消。

</div>

<div data-mb-solution="sol-lfd-01-material-segment" data-mb-for="lfd-01-material-segment">

**1.5** 时间 $t$ 的曲线为 $\xi\mapsto\Phi_{t,s}(a(\xi))$，其参数导数是 $F(t,s,a(\xi))a'(\xi)$。因此长度为

$$
\int_0^1|F(t,s,a(\xi))a'(\xi)|\,d\xi .
$$

在水平剪切下，$F(t,s,a(\xi))$ 是常矩阵，$a'(\xi)=(0,1)^{\mathsf T}$ 被送到 $(g,1)^{\mathsf T}$，所以长度为 $\sqrt{1+g^2}$。

</div>

## 第二章　被动标量的梯度与周期剪切

<div data-mb-solution="sol-lfd-02-passive-shear" data-mb-for="lfd-02-passive-shear">

**2.1** 逆流为 $(x,y)\mapsto(x-g y,y)$，其中 $g=\gamma(t-s)$。故

$$
f(t,x,y)=\sin(x+(1-g)y),\qquad
\nabla f(t,x,y)=\cos(x+(1-g)y)(1,1-g)^{\mathsf T}.
$$

最大梯度长度为 $\sqrt{1+(1-g)^2}$。在质点轨道 $(x,y)=(a_1+g a_2,a_2)$ 上，正弦的自变量为 $a_1+a_2$，所以读数恒为 $\sin(a_1+a_2)$。

</div>

<div data-mb-solution="sol-lfd-02-passive-singular-directions" data-mb-for="lfd-02-passive-singular-directions">

**2.2** 写 $F=Q\,\operatorname{diag}(\sigma_1,\sigma_2)P^{\mathsf T}$，其中 $P,Q$ 正交，$\sigma_1\ge\sigma_2>0$。则 $F^{-\mathsf T}=Q\,\operatorname{diag}(\sigma_1^{-1},\sigma_2^{-1})P^{\mathsf T}$。取 $P$ 的第二列作为初始梯度，输出长度为 $\sigma_2^{-1}=\sigma_1$。取 $P$ 的第一列，输出长度为 $\sigma_1^{-1}$。这两方向正交，任何相应的单位向量 $w$ 都可通过初始标量 $f_0(a)=w\cdot a$ 实现。

</div>

<div data-mb-solution="sol-lfd-02-two-positive-shears" data-mb-for="lfd-02-two-positive-shears">

**2.3** 式 (2.2) 给 $M=\begin{pmatrix}1&1\\1&2\end{pmatrix}$。其特征多项式为 $\lambda^2-3\lambda+1$，特征值为 $(3+\sqrt5)/2$ 和 $(3-\sqrt5)/2$。令 $\lambda_+=(3+\sqrt5)/2$，长期指数是 $\tfrac12\log\lambda_+$。向量 $(1,\lambda_+-1)^{\mathsf T}$ 被 $M$ 乘以 $\lambda_+$，因为第一坐标变成 $\lambda_+$，第二坐标变成 $2\lambda_+-1=\lambda_+(\lambda_+-1)$。将此向量归一化便得所求方向。

</div>

<div data-mb-solution="sol-lfd-02-elliptic-shear-cycle" data-mb-for="lfd-02-elliptic-shear-cycle">

**2.4** 此时 $M=\begin{pmatrix}1&1\\-1&0\end{pmatrix}$。直接乘法可核对 $M^2=M-I$，所以 $M^3=M^2-M=-I$，并有 $M^6=I$。六个周期结束时为 $t=12$，从时刻零算起的变形梯度是 $I$，故 $\Lambda(12,0,x)=0$。

</div>

<div data-mb-solution="sol-lfd-02-gradient-norm-while-l2-fixed" data-mb-for="lfd-02-gradient-norm-while-l2-fixed">

**2.5** 流映射是 $(a_1,a_2)\mapsto(e^{\alpha t}a_1,e^{-\alpha t}a_2)$，行列式为一。故

$$
f(t,x,y)=\psi(e^{-\alpha t}x)\psi(e^{\alpha t}y),\qquad
\partial_y f(t,x,y)=e^{\alpha t}\psi(e^{-\alpha t}x)\psi'(e^{\alpha t}y).
$$

换元 $a_1=e^{-\alpha t}x$、$a_2=e^{\alpha t}y$ 时积分的 Jacobian 为一，因此 $\|f(t)\|_2=\|f_0\|_2$。对第二式作同一换元，得到 $\|\partial_y f(t)\|_2=e^{\alpha t}\|\partial_y f_0\|_2$。由于非零的紧支撑 $\psi$ 不能处处有零导数，增长项的初始范数严格为正。

</div>
