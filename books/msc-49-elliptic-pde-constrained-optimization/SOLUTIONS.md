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

## 第三章　用同一张网格传递载荷时，误差怎样进入代价

<div data-mb-solution="sol-elliptic-control-03-01" data-mb-for="elliptic-control-03-01">

**3.1** $V_h$ 由帽函数 $\varphi$ 张成，且其导数在两个半区间上分别为 $2,-2$，故 $\mathfrak a(\varphi,\varphi)=4$。记 $S_hw=b\varphi$，用 $v_h=\varphi$ 测试得 $b=(w,\varphi)_H/4$。当 $w=1$，帽函数下方的面积为 $1/2$，故 $S_h1=\varphi/8$。由于 $\int_0^1\varphi^2\,dx=1/3$，有 $S_h\varphi=\varphi/12$。算子的值域是一维，任何非零特征值的特征向量都落在值域内，因此 $1/12$ 是唯一非零特征值。

</div>

<div data-mb-solution="sol-elliptic-control-03-02" data-mb-for="elliptic-control-03-02">

**3.2** 粗网格空间包含在细网格空间中，因为细分单元保留原来在该单元仿射的性质。令 $y_f=S_{\mathrm{fine}}w$、$y_c=S_{\mathrm{coarse}}w$。两方程在粗空间的任一测试函数上右端相同，故 $\mathfrak a(y_f-y_c,y_c)=0$。取各自的解作为各自方程的测试函数得 $(w,y_f-y_c)_H=\|y_f\|_{\mathfrak a}^2-\|y_c\|_{\mathfrak a}^2$，再用正交平方和便是所求。

</div>

<div data-mb-solution="sol-elliptic-control-03-03" data-mb-for="elliptic-control-03-03">

**3.3** 当 $c=0$，第 3.3 节给出 $S_h1=I_h S1$。设 $s=x-x_j$，则这一单元上的误差二阶导数为 $-1$，两个端点为零，所以误差为 $s(h_j-s)/2$，导数为 $h_j/2-s$。在 $[0,h_j]$ 上积分得到

$$
\int_0^{h_j}(h_j/2-s)^2\,ds=\frac{h_j^3}{12},\qquad
\frac14\int_0^{h_j}s^2(h_j-s)^2\,ds=\frac{h_j^5}{120} .
$$

后一式可令 $s=h_jt$，再积 $t^2-2t^3+t^4$。对单元求和即得两条平方误差恒等式。

</div>

<div data-mb-solution="sol-elliptic-control-03-04" data-mb-for="elliptic-control-03-04">

**3.4** 设 $y_i=S_{h,i}w$，$e=y_1-y_2$，并记由 $c_1$ 定义的能量内积为 $\mathfrak a_1$。两式相减后，用 $e$ 测试得到 $\mathfrak a_1(e,e)=((c_2-c_1)y_2,e)_H$。于是

$$
\|e\|_{\mathfrak a_1}^2\leq\|c_1-c_2\|_\infty\|y_2\|_H\|e\|_H
\leq\|c_1-c_2\|_\infty\|w\|_H\|e\|_{\mathfrak a_1} .
$$

若 $e=0$，所需估计直接成立。否则约去 $\|e\|_{\mathfrak a_1}$，由 $\|e\|_H\leq\|e\|_{\mathfrak a_1}$ 得结论，对单位载荷取上确界即可。

</div>

<div data-mb-solution="sol-elliptic-control-03-05" data-mb-for="elliptic-control-03-05">

**3.5** 记 $E_j=(x_j,x_{j+1})$、$e=Sw-S_hw$。第 3.3 节的节点插值公式说明 $e$ 在两个单元端点都为零，且 $S_hw$ 在该单元内仿射。由 $-(Sw)''=w$，得 $-e''=w$ 几乎处处。由一端的零值和 Cauchy–Schwarz，$\|e\|_{L^2(E_j)}\leq h_j\|e'\|_{L^2(E_j)}$。积分分部的端点项为零，因而

$$
\|e'\|_{L^2(E_j)}^2=(w,e)_{L^2(E_j)}\leq h_j\|w\|_{L^2(E_j)}\|e'\|_{L^2(E_j)} .
$$

若导数范数为零，$e$ 已等于零。若导数范数为正，约掉它再用一遍前面的零端点估计，便得 $\|e\|_{L^2(E_j)}\leq h_j^2\|w\|_{L^2(E_j)}$。当该处载荷为零，这个界和连续性一起给出单元上的零误差。

</div>

## 第四章　状态用网格表示，控制在哪些点达到上限

<div data-mb-solution="sol-elliptic-control-04-01" data-mb-for="elliptic-control-04-01">

**4.1** 写 $u=b\varphi+z$，其中 $(z,\varphi)_H=0$。习题 3.1 给 $S_hz=0$、$S_h\varphi=\varphi/12$。$z$ 只给代价增加了 $\alpha\|z\|_H^2/2$，所以最优控制必须有 $z=0$。对 $b$ 最小化 $(b/12-d)^2+\alpha b^2$，求导得 $(1/144+\alpha)b=d/12$。故唯一极小者为

$$
u_h=\frac{12d}{1+144\alpha}\varphi .
$$

</div>

<div data-mb-solution="sol-elliptic-control-04-02" data-mb-for="elliptic-control-04-02">

**4.2** 额外约束把 $u$ 限为 $b\varphi$，逐点的盒约束等价于 $0\leq b\leq1$。给定 $d=24+11/96$ 与 $\alpha=1$，习题 4.1 中的一元二次函数的无约束极小系数为 $12d/145>1$。故可行区间最优系数为 $b=1$。变分离散下的最优控制为 $\min\{1,2\varphi\}$。再次利用帽函数两支的换元，有

$$
\|\min\{1,2\varphi\}-\varphi\|_H^2
=\int_0^{1/2}t^2\,dt+\int_{1/2}^1(1-t)^2\,dt=\frac1{12} .
$$

所求距离为 $1/\sqrt{12}$。

</div>

<div data-mb-solution="sol-elliptic-control-04-03" data-mb-for="elliptic-control-04-03">

**4.3** 令两份数据的梯度分别为 $G_h,\widetilde G_h$，并写 $e=u_h-\widetilde u_h$。在两次变分不等式中互换测试控制，得 $(G_h(u_h),e)_H\leq0$ 与 $(\widetilde G_h(\widetilde u_h),e)_H\geq0$。又有

$$
\alpha\|e\|_H^2\leq(G_h(u_h)-G_h(\widetilde u_h),e)_H
\leq(\widetilde G_h(\widetilde u_h)-G_h(\widetilde u_h),e)_H .
$$

第一条不等式用到了 $S_h$ 自伴，额外的平方项是 $\|S_he\|_H^2$。右端的梯度差等于 $S_h^2(\widetilde f-f)-S_h(\widetilde y_d-y_d)$。Cauchy–Schwarz 与算子范数给出所需上界，$e\ne0$ 时约去 $\alpha\|e\|_H$，而 $e=0$ 时结论直接成立。

</div>

<div data-mb-solution="sol-elliptic-control-04-04" data-mb-for="elliptic-control-04-04">

**4.4** 第 3.1 节有 $\|S_hz\|_{\mathfrak a}\leq\|z\|_H$。对状态分解

$$
y_h(u_h)-y_*=S_h(u_h-u_*)+(S_h-S)(f+u_*) .
$$

第一项用能量稳定性，第二项用定理 3.2 的一阶能量误差。伴随差写成 $S_h(y_h(u_h)-y_*)+(S_h-S)(y_*-y_d)$，同样分别用能量稳定性和一阶误差。两式便得到所需界，其中伴随的第一项可用定理 4.2 的二阶 $H$ 误差估计。

</div>

<div data-mb-solution="sol-elliptic-control-04-05" data-mb-for="elliptic-control-04-05">

**4.5** 梯度差由自伴算子 $A_h=\alpha I+S_h^2$ 作用在控制差上。它满足 $(A_hw,w)_H\geq\alpha\|w\|_H^2$ 和 $\|A_h\|_{H\to H}\leq\alpha+1$。展开 $\|w-\gamma A_hw\|_H^2$，得到其至多为 $[1-2\gamma\alpha+\gamma^2(\alpha+1)^2]\|w\|_H^2=q^2\|w\|_H^2$。再用盒投影的 $1$-Lipschitz 性，得 $T_h$ 的收缩界。由命题 4.1 的变分不等式和投影判据，$u_h=T_hu_h$，所以

$$
\|v-u_h\|_H\leq\|v-T_hv\|_H+q\|v-u_h\|_H .
$$

由 $q<1$，移项并加上定理 4.2 的控制误差，即得

$$
\|v-u_*\|_H\leq\frac{\|v-T_hv\|_H}{1-q}+\frac{B^2Dh^2}{\alpha},
\qquad D=\|y_*-y_d\|_H+\|f+u_*\|_H .
$$

</div>
