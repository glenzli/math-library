# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**1.1** 此时 $A=F^{-1}H=\operatorname{diag}(1,-1,0)$，迹为零，故命题 1.1 给出
$$
F(t)=(1-t^2)^{-1/3}
\operatorname{diag}(2(1+t),1-t,1/2),
\qquad |t|<1.
$$
其行列式为 $(1-t^2)^{-1}(1-t^2)=1$，在零点的导数为 $H$。直接取 $F+tH$ 则没有前面用于恢复体积的因子，行列式为 $1-t^2$，只在 $t=0$ 时等于一。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**1.2** 普通梯度是 $2G$。由约束功公式知 $P=2G-pG^{-\mathsf T}$，
$$
\sigma=2GG^{\mathsf T}-pI
=\operatorname{diag}(18-p,2-p,2/9-p).
$$
第三项为零要求 $p=2/9$；从而
$$
P=\operatorname{diag}(160/27,16/9,0),\qquad
\sigma=\operatorname{diag}(160/9,16/9,0).
$$
检查 $PG^{\mathsf T}$ 确实等于上述当前应力。压力唯一来自指定的第三方向当前应力。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**1.3** 用 $p=\mu/\lambda$ 使横向应力为零，得 $p=3/2$。因轴向当前应力 $\sigma_{11}=\mu(\lambda^2-\lambda^{-1})$，在 $\lambda=2$ 得 $\sigma_{11}=21/2$，进而 $P_{11}=21/4$。沿规定的形变路径，储能为
$$
W=\frac{\mu}{2}(\lambda^2+2\lambda^{-1}-3),
\qquad
\frac{dW}{d\lambda}=\mu(\lambda-\lambda^{-2}).
$$
当 $\lambda=2,\mu=3$ 时该导数正是 $21/4$。这是侧应力为零时端点伸长的名义应力，与用当前面积表示的轴向应力不同。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**1.4** 因 $\sigma_{12}/\gamma=4$，有 $c_1+c_2=4$。又
$$
c_2=-\frac{\sigma_{22}-\sigma_{33}}{\gamma^2}
=\frac64=\frac32,
\qquad c_1=\frac52.
$$
它们满足 $c_1>0,c_2\ge0$。剩余法向应力差为 $(c_1+c_2)\gamma^2=16$。这里未规定任何一个绝对应力，因此也不需要恢复未知压力。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**1.5** 两组参数和都等于 $3$，故剪切能量都为 $3\gamma^2/2$，切向应力都为 $3\gamma$。但单向伸长的名义应力为
$$
P_{11}=c_1(\lambda-\lambda^{-2})+c_2(1-\lambda^{-3}).
$$
代入 $\lambda=4$，第一种为 $3(4-1/16)=189/16$，第二种为 $(4-1/16)+2(1-1/64)=189/32$。它们的名义应力不同；剪切能量在所给形变路径上相等，并不使两能量在整个保体积变形空间上相等。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**2.1** 曲线行列式恒为一，且有 $F'(0)=H$、$F''(0)=\operatorname{diag}(1,1,0)$。所以
$$
I:F''(0)=2=\operatorname{tr}(H^2).
$$
在单位构型，$\nabla W(I)-L=p_0 I$，因此沿曲线求两次导数所得的普通 Hessian 项为 $\mu|H|^2=2\mu$，而由曲线加速度产生的项为 $p_0 I:F''(0)=2p_0$。总和 $2(\mu+p_0)$ 与定理 2.1 一致。即使切向量的迹为零，曲线加速度的迹仍不为零。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**2.2** 驻点关系给 $L=2\mu I$。沿该曲线，$\det F(t)=e^{t+t-2t}=1$，并且
$$
\Phi(F(t))-\Phi(I)=
\frac\mu2(2e^{2t}+e^{-4t}-3)
-2\mu(2e^t+e^{-2t}-3).
$$
第一个括号的展开为 $12t^2-8t^3+O(t^4)$；第二个括号为 $3t^2-t^3+O(t^4)$。因此总能量差的首项为 $-2\mu t^3$。任意充分小的正 $t$ 都使能量严格降低，故 $I$ 不是局部极小。这也给出一个二阶非负但三阶即失败的例子。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**2.3** 这里 $F_0^{-1}H=\frac12 e_1\otimes e_3$，迹为零且平方为零。矩阵 $F_0+tH$ 上三角，三个对角元的乘积仍为一。由直接求逆或定理前的逆矩阵公式得
$$
(F_0+tH)^{-1}=\begin{pmatrix}
1/2&0&-t\\0&1&0\\0&0&2
\end{pmatrix}.
$$
于是 $|H|^2=1$，$|F_0^{-1}HF_0^{-1}|^2=1$，代入定理 2.3 得 $Q(H)=3+2=5$。这里未先把 $H$ 右乘 $F_0$，所以不能直接用当前剪切的坐标公式求同一个数。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**2.4** 当前剪切使 $H=(e_i\otimes e_j)F_0$，故按第 2.4 节
$$
Q_{12}=2/4+1/16=9/16,\qquad
Q_{21}=32+4=36,\qquad
Q_{23}=2/4+4=9/2.
$$
$Q_{12}$ 和 $Q_{21}$ 所用的底层拉伸平方和逆平方不同。将它们交换需要同时适当旋转底层形变方向，才对应各向同性的同类实验；若 $F_0$ 固定，则交换这两个方向未必保留响应。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**2.5** 此时 $L=-\mu I$，并且每个转动的 $W$ 都为零。沿 $R(t)$ 有
$$
\Phi(R(t))-\Phi(I)=
\mu(\operatorname{tr}R(t)-3)=2\mu(\cos t-1).
$$
对于充分小的非零 $t$，这个值为负，故 $I$ 不是局部极小。另一方面取 $H=e_1\otimes e_2$，则 $I+tH$ 保体积，能量为 $\mu t^2/2$。因 $H$ 的迹为零，外力项相对 $I$ 不变，故总能量差为 $\mu t^2/2$，在每个非零 $t$ 都严格为正。两个变化方向的符号相反，具体说明只见秩一方向的正性不能推断一般切方向的正性。

</div>
