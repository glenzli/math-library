# 第二十三章　圆孔解能否绕一圈仍接得回来

上章的圆孔应力满足局部方程和孔壁牵引，但外域并不单连通。如果这些应变只能在切开的一片区域里写成位移，就不能用作整张平板的解。本章直接算出单值位移，把常见的双向拉伸、远处剪切和孔内均匀压力放在同一组读数里，并看清远处主方向怎样决定孔边最大的切向应力。

## 23.1　把任意远处对称应力拆成三份

设均匀二维各向同性本构为 $\Sigma=2\mu E+\lambda\,\operatorname{tr}(E)I$，$\mu>0$、$\lambda+\mu>0$。给定任意常数远处应力矩阵，写为
$$
\Sigma_\infty=
\begin{pmatrix}P+D&S\\S&P-D\end{pmatrix},\qquad
Q(\theta)=D\cos(2\theta)+S\sin(2\theta),\qquad z=a^2/r^2.
$$
其极坐标下的无孔应力为 $P+Q,P-Q,Q'/2$，分别对应径向、切向、剪切。孔内均匀压力记 $p\ge0$，使孔边径向应力为 $-p$，剪切为零。这个负号来自牵引 $-p n$，其中孔边材料外法向 $n=-e_r$。

轴对称势取 $P r^2/2-(P+p)a^2\log(r/a)$。再将第二十二章的二次谐波同时用于正弦和余弦，取偏载势 $-(r^2-2a^2+a^4/r^2)Q(\theta)/2$，得到
$$
\begin{aligned}
\Sigma_{rr}&=P-(P+p)z+(1-4z+3z^2)Q,\\
\Sigma_{\theta\theta}&=P+(P+p)z-(1+3z^2)Q,\\
\Sigma_{r\theta}&=\tfrac12(1+2z-3z^2)Q'.
\end{aligned}
\tag{23.1}
$$
把 $z$ 取为零或一，分别核对远处应力和孔壁牵引。取 $P=D=T/2,S=p=0$，式 (23.1) 就回到上章的单向拉伸。

## 23.2　单值位移的显式核对

为简化逆本构，定义 $Y=4\mu(\lambda+\mu)/(\lambda+2\mu)$、$\nu=\lambda/(\lambda+2\mu)$。代入逆本构式可得
$$
Y E_{rr}=\Sigma_{rr}-\nu\Sigma_{\theta\theta},\qquad
Y E_{\theta\theta}=\Sigma_{\theta\theta}-\nu\Sigma_{rr},\qquad
Y E_{r\theta}=(1+\nu)\Sigma_{r\theta}.
\tag{23.2}
$$
这些是此处的二维常数，不需要把它们与未约化的三维材料常数等同。定义
$$
U(r)=(1+\nu)r+4a^2/r-(1+\nu)a^4/r^3,\qquad
V(r)=(1+\nu)r+2(1-\nu)a^2/r+(1+\nu)a^4/r^3 .
$$
可取全域位移
$$
\begin{aligned}
Y u_r&=(1-\nu)Pr+(1+\nu)(P+p)a^2/r+U(r)Q(\theta),\\
Y u_\theta&=\tfrac12 V(r)Q'(\theta).
\end{aligned}
\tag{23.3}
$$

**核对。** 令 $E_{rr}=\partial_r u_r$，$E_{\theta\theta}=(u_r+\partial_\theta u_\theta)/r$，$2E_{r\theta}=\partial_r u_\theta-u_\theta/r+\partial_\theta u_r/r$。轴对称部分在前两式各给 $(1-\nu)P$，并分别减、加 $(1+\nu)(P+p)z$。对于偏载部分，用 $Q''=-4Q$，其径向、切向应变的系数分别为 $U'$ 与 $(U-2V)/r$；它们直接化为 $1+\nu-4z+3(1+\nu)z^2$ 与 $-(1+\nu)+4\nu z-3(1+\nu)z^2$，与 (23.1)、(23.2) 相符。剪切中 $2Y E_{r\theta}$ 的 $Q'$ 系数为 $U/r+(V'-V/r)/2=(1+\nu)(1+2z-3z^2)$，也吻合。角坐标只经 $Q,Q'$ 进入，且极坐标单位基也是周期的，故绕孔一圈没有位移增量。这一步为上章及本章的应力场补上了全局相容性。

若进一步限定所求位移在无穷远减去固定的背景仿射位移后为 $O(r^{-1})$，梯度误差为 $O(r^{-2})$，则这样归一化的解也唯一。事实上，两解之差 $w$ 满足齐次平衡与孔边零牵引；在 $a<r<L$ 上用 $w$ 分部积分，能量只剩外边界的 $\int_{|x|=L}w\cdot\Sigma(w)e_r\,ds$，它按衰减条件是 $O(L^{-2})$。令 $L\to\infty$，非负应变能必为零，故 $w$ 是刚体小位移；它又衰减到零，因此恒为零。式 (23.3) 的 $r$ 项给出背景仿射位移，其余项满足该衰减要求。这个唯一性针对固定的远场归一化，不把刚体平移本身当成弹性差异。

## 23.3　主方向在孔边留下怎样的最大值

定义 $\rho=\sqrt{D^2+S^2}$，远处两主应力为 $\sigma_1=P+\rho$、$\sigma_2=P-\rho$。若 $\rho>0$，取 $\alpha$ 为大主应力方向，则 $Q(\theta)=\rho\cos(2(\theta-\alpha))$。孔边的径向应力和剪切已固定，切向读数为
$$
\Sigma_{\theta\theta}(a,\theta)=2P+p-4Q(\theta).
$$
因此最大、最小切向应力为
$$
\max_\theta\Sigma_{\theta\theta}(a,\theta)=3\sigma_1-\sigma_2+p,\qquad
\min_\theta\Sigma_{\theta\theta}(a,\theta)=3\sigma_2-\sigma_1+p .
\tag{23.4}
$$
最大值在与大主应力方向垂直的位置，最小值在大主应力方向上；若远处两主应力相等，孔边读数与角度无关。均匀压力只给切向应力加一个常数，所以不改变哪两个位置是峰值。这是在孔边比较一个应力分量，既不是比较材料何处先失效，也不是将外域所有点的强度归结为同一个数。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1（把剪切核对展开到底）。** 从 (23.3) 显式计算 $U/r+(V'-V/r)/2$ 关于 $z$ 的多项式，核对剪切应变与应力的比例。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2（远处是纯剪切）。** 取 $P=D=p=0$、$S>0$。求孔边切向应力的极大与极小值及其角度，再用远处主应力方向检验位置。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3（等向加载加孔内压力）。** 取 $D=S=0$，求应力和径向位移。当 $P=-p$ 时，解释为何这时没有孔造成的额外扰动。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4（显式位移的远场归一化）。** 由 (23.3) 找到背景仿射位移的两个极坐标分量，估计与它的位移、梯度之差。说明把角度增加 $2\pi$ 时为何不会多出一个刚体转动。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5（转过的双向拉伸）。** 设远处主应力为 $T$ 与 $T/3$，其中 $T>0$，大主方向与 $x$ 轴成 $\pi/6$，孔内无压力。计算孔边最大、最小切向应力和对应角度。

</div>
