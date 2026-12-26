# 习题解答

## 第一章　先解出状态，再寻找最便宜的分布力

<div data-mb-solution="sol-elliptic-control-01-01" data-mb-for="elliptic-control-01-01">

**1.1** 取 $y(x)=x(1-x)/2$，则两端为零且 $-y''=1$。对每个 $v\in V$ 积分分部得到 $\int_0^1 y'v'=\int_0^1 v$，由弱解唯一性它就是 $S1$。直接计算，

$$
\int_0^1 |y'|^2\,dx=\frac14\int_0^1(1-2x)^2\,dx=\frac1{12}.
$$

另一方面，弱方程以 $v=y$ 测试给 $\int |y'|^2=\int y$。右边为 $\frac12(1/2-1/3)=1/12$，与直接计算一致。

</div>

<div data-mb-solution="sol-elliptic-control-01-02" data-mb-for="elliptic-control-01-02">

**1.2** 记 $z=y_1-y_2$，将两个弱方程做差，用系数 $c_1$ 的形式写为

$$
\mathfrak a_{c_1}(z,v)=(w_1-w_2,v)_H+\int_0^1(c_2-c_1)y_2v.
$$

以 $v=z$ 测试，左边至少是 $\|z\|_V^2$，右边绝对值至多

$$
\bigl(\|w_1-w_2\|_H+\|c_1-c_2\|_\infty\|y_2\|_H\bigr)\|z\|_H .
$$

因 $\|z\|_H\leq\|z\|_V$，当 $\|z\|_V>0$ 可约去一个因子；当 $\|z\|_V=0$ 时结论成立。

</div>

<div data-mb-solution="sol-elliptic-control-01-03" data-mb-for="elliptic-control-01-03">

**1.3** 令 $\Lambda_j=(j\pi)^2+c_0$，则 $S\phi_j=\phi_j/\Lambda_j$。$\phi_1,\phi_2$ 相互正交，且 $\|\phi_j\|_H^2=1/2$，这些等式可直接用正弦乘积积分验证。将任意 $u$ 分解为 $u=A_1\phi_1+A_2\phi_2+w$，其中 $w$ 与这两项正交。由 $S$ 自伴，$Sw$ 也与二者正交。因此

$$
J(u)=\frac12\sum_{j=1}^2\left[\left(\frac{f_j+A_j}{\Lambda_j}-d_j\right)^2
+\alpha A_j^2\right]\|\phi_j\|_H^2
+\frac12\bigl(\|Sw\|_H^2+\alpha\|w\|_H^2\bigr).
$$

$w$ 项在 $w=0$ 唯一最小。两个标量平方项独立最小化，得到 $A_j=(d_j\Lambda_j-f_j)/(1+\alpha\Lambda_j^2)$。所以最优控制是这两个系数给出的线性组合，所用分解只需要两个正交方向。

</div>

<div data-mb-solution="sol-elliptic-control-01-04" data-mb-for="elliptic-control-01-04">

**1.4** $\ell\in H$ 且属于 $C$，所以非空。凸性由每点的可行区间是凸集得到。若 $u_n\in C$ 且 $u_n\to u$ 于 $H$，则

$$
\|(\ell-u)_+\|_H\leq\|u-u_n\|_H,\qquad
\|(u-r)_+\|_H\leq\|u-u_n\|_H.
$$

这里分别使用 $(\ell-u_n)_+=0$、$(u_n-r)_+=0$ 和正部函数的 $1$-Lipschitz 性。令 $n\to\infty$，两正部函数均几乎处处为零，所以 $u\in C$，闭性成立。

</div>

<div data-mb-solution="sol-elliptic-control-01-05" data-mb-for="elliptic-control-01-05">

**1.5** 记 $\Lambda=\pi^2+c_0$，则控制 $A\phi$ 的成本是 $\frac12[(A/\Lambda-d)^2+\alpha A^2]\|\phi\|_H^2$。将关于 $A$ 的部分完成平方，得一个正倍数的 $(A-A_0)^2$ 加常数，其中 $A_0=d\Lambda/(1+\alpha\Lambda^2)$。在区间 $[L,R]$ 上取最小值，恰是取最接近 $A_0$ 的点。所以 $A_*=\min\{R,\max\{L,A_0\}\}$。

</div>

## 第二章　一条伴随方程怎样给出每处的用力上限

<div data-mb-solution="sol-elliptic-control-02-01" data-mb-for="elliptic-control-02-01">

**2.1** 写 $z=-p(u_*)/\alpha$。当 $\ell<u_*<r$，投影没有截断，故 $z=u_*$，于是 $G_*=\alpha(u_*-z)=0$。当 $u_*=\ell<r$，须有 $z\leq\ell$，故 $G_*\geq0$。同理 $u_*=r>\ell$ 时 $z\geq r$，给 $G_*\leq0$。若 $\ell=r$，任何 $z$ 均被截到该共同值，所以该处没有关于 $G_*$ 的符号要求。

</div>

<div data-mb-solution="sol-elliptic-control-02-02" data-mb-for="elliptic-control-02-02">

**2.2** 当 $\alpha=1$，有 $L=1+\|S\|^2\leq2$，故任意 $0<\gamma<1/2$ 均满足 $\gamma<2/L^2$。取 $\gamma=1/4$，则

$$
1-2\gamma+\gamma^2 L^2\leq 1-\frac12+\frac14=\frac34.
$$

因此收敛因子可用 $\sqrt3/2$ 上界。

</div>

<div data-mb-solution="sol-elliptic-control-02-03" data-mb-for="elliptic-control-02-03">

**2.3** 投影公式要求

$$
u_*(x)=\max\{-1,\min\{1,-2\sin(2\pi x)\}\}.
$$

取 $y_d=S u_*-8\pi^2\sin(2\pi x)$。因为 $S(4\pi^2\sin(2\pi x))=\sin(2\pi x)$，所以 $S(Su_*-y_d)=2\sin(2\pi x)=p_*$。这证明给定目标下 $p_*$ 确为 $u_*$ 的伴随，而投影等式保证最优性。当 $\sin(2\pi x)\geq1/2$，即 $x\in[1/12,5/12]$，取 $u_*=-1$；当 $\sin(2\pi x)\leq-1/2$，即 $x\in[7/12,11/12]$，取 $u_*=1$。其余点上的控制严格位于盒内。

</div>

<div data-mb-solution="sol-elliptic-control-02-04" data-mb-for="elliptic-control-02-04">

**2.4** 令 $z=u_1-u_2$。对第一个最优性不等式，取 $v=u_2$。对第二个，取 $v=u_1$。两式相加，得到

$$
\bigl(\alpha z+S^2z-S(y_{d,1}-y_{d,2}),\,z\bigr)_H\leq0 .
$$

由 $S$ 自伴，

$$
\alpha\|z\|_H^2+\|Sz\|_H^2
\leq \bigl(S(y_{d,1}-y_{d,2}),z\bigr)_H
\leq\|S\|\|y_{d,1}-y_{d,2}\|_H\|z\|_H.
$$

若 $z=0$，结论成立。否则去掉左侧第二项并约去 $\alpha\|z\|_H$，即得所求界。

</div>

<div data-mb-solution="sol-elliptic-control-02-05" data-mb-for="elliptic-control-02-05">

**2.5** 记 $\phi(x)=\sin(\pi x)$，则 $S\phi=\phi/\pi^2$。在零控制时状态为零。若 $y_d=-\phi$，则 $G(0)=p(0)=S\phi\geq0$，对可行的 $v\geq0$ 有 $(G(0),v)_H\geq0$，满足定理 2.2 的最优性条件，所以零控制最优。若 $y_d=\phi$，则 $G(0)=-S\phi$，而 $v=\phi$ 可行，且

$$
(G(0),v)_H=-(S\phi,\phi)_H=-\frac1{2\pi^2}<0.
$$

此时必要条件失效，故零控制不再最优。

</div>
