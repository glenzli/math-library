# 习题解答

## 第一章　连线与交点怎样随坐标移动

<div data-mb-solution="tpg-change-chart-answer" data-mb-for="tpg-change-chart">

**解答 1.1。** 从 $U_0$ 出发，代表写成 $(1,u,v)$，重叠条件是 $u\ne0$。除以 $u$ 得 $(1/u,1,v/u)$，所以 $(r,s)=(1/u,v/u)$。反向在 $U_1$ 中写 $(r,1,s)$，重叠条件是 $r\ne0$，除以 $r$ 给 $(u,v)=(1/r,s/r)$。对点列 $[1:n:n]$，$n\geq1$ 时它在两个图内。$U_1$ 坐标为 $(1/n,1)$，趋于 $(0,1)$，故极限是 $[0:1:1]$。从图坐标回到射影空间的映射连续，所以这一图中的收敛就是射影点的收敛。极限仍在 $U_1$，而它不在 $U_0$。

</div>

<div data-mb-solution="tpg-metric-incidence-answer" data-mb-for="tpg-metric-incidence">

**解答 1.2。** 单位代表满足 $\|u-v\|^2=2-2\langle u,v\rangle$ 及 $\|u+v\|^2=2+2\langle u,v\rangle$，故取较小者得到 $d^2=2-2|\langle u,v\rangle|$。对实射影平面，单位代表可选成彼此正交，所以最大距离为 $\sqrt2$，且当且仅当内积为零时取到。对 $P=[x]$ 与法向点 $[\ell^\sharp]$，任取其单位代表，内积为零等价于 $\langle x,\ell^\sharp\rangle=\ell(x)=0$。因此 $P$ 在 $[\ell]$ 上，当且仅当 $d(P,[\ell^\sharp])=\sqrt2$。

</div>

<div data-mb-solution="tpg-two-limits-answer" data-mb-for="tpg-two-limits">

**解答 1.3。** $t\ne0$ 时，$P_t,Q_t$ 的第一坐标同为 $1$，第二坐标不同，两点均满足 $x_2-t^2 x_0=0$。故连线的系数类是 $[-t^2:0:1]$，在 $V_2$ 中趋于 $[0:0:1]$，即 $x_2=0$。$P_t,R_t$ 第一、第二坐标相同，第三坐标不同，都满足 $x_1-tx_0=0$。故连线的系数类为 $[-t:1:0]$，在 $V_1$ 中趋于 $[0:1:0]$，即 $x_1=0$。三个点在 $U_0$ 中都趋于 $[1:0:0]$。两条极限线不同，且都经过这个极限点。

</div>

<div data-mb-solution="tpg-projective-equivariance-answer" data-mb-for="tpg-projective-equivariance">

**解答 1.4。** 向量映射 $x\mapsto Ax$ 和泛函映射 $\ell\mapsto\ell\circ A^{-1}$ 都是连续线性同构。它们将非零比例类送到非零比例类，所以给出连续的射影映射。将 $A$ 换成 $A^{-1}$ 得到两空间上的逆映射，从而两者都是自同胚。关联由

$$
(\ell\circ A^{-1})(Ax)=\ell(x)
$$

保持。若 $L$ 是两异点的连线，变换后的 $L$ 仍经过变换后的两点，故由唯一性是它们的连线。若 $P$ 是两异线的交点，变换后的 $P$ 仍在两条变换后的线上，故是它们的交点。若 $\ell(x)=c^{\mathsf T}x$，系数列向量 $c$ 的像是 $(A^{-1})^{\mathsf T}c$，因为 $(\ell\circ A^{-1})(x)=c^{\mathsf T}A^{-1}x$。

</div>

<div data-mb-solution="tpg-meet-closure-answer" data-mb-for="tpg-meet-closure">

**解答 1.5。** 两条件 $P\in L$ 和 $P\in M$ 分别是坐标投影下闭集 $I$ 的原像，所以它们定义的三元组集合闭，且包含 $\Gamma_m$。当 $L\ne M$ 时，两线唯一的交点就是 $P$，三元组已在 $\Gamma_m$ 中。当 $L=M=[\ell]$ 且 $P=[x]\in L$ 时，$x^\circ$ 是包含 $\ell$ 的二维泛函空间。取 $k\in x^\circ\setminus\mathbb R\ell$，令 $M_t=[\ell+tk]$，其中 $t\ne0$。$L,M_t$ 均过 $P$ 且互异，故 $m(L,M_t)=P$。当 $t\to0$，由连续商投影知 $M_t\to L$，所以 $(L,L,P)$ 属于图的闭包。两种情形用尽了所有满足关联的三元组，故得到整个闭包。任意 $P\in L$ 都可以由这个构造实现为交点极限。

</div>

## 第二章　关联旗怎样成为圆周丛中的点

<div data-mb-solution="tpg-flag-coordinate-answer" data-mb-for="tpg-flag-coordinate">

**解答 2.1。** 在 $U_0$ 中，$x_1=2,x_2=-1$。纤维代表取 $(u,v)=(3,4)$，所以 $\ell_0=-2\cdot3+4=-2$，所得直线为 $[-2:3:4]$。直接代入有 $-2+6-4=0$。在 $\Phi_1$ 中须保留 $\ell_0,\ell_2$，故参数是 $[-2:4]=[-1:2]$。在 $\Psi_2$ 中保留 $x_0,x_1$，故参数为 $[1:2]$。线图 $V_2$ 的归一化方程系数为 $(-1/2,3/4,1)$，反向公式给

$$
x_2=-(-1/2)\cdot1-(3/4)\cdot2=-1.
$$

因此恢复 $P=[1:2:-1]$。

</div>

<div data-mb-solution="tpg-triple-transition-answer" data-mb-for="tpg-triple-transition">

**解答 2.2。** 在 $\Phi_0$ 里取 $(\ell_1,\ell_2)=(u,v)$。由 $P=[1:s:t]$ 上的关联等式，$\ell_0=-su-tv$，所以

$$
\Phi_0\to\Phi_1:\quad [u:v]\longmapsto[-su-tv:v].
$$

在 $\Phi_1$ 中取 $(\ell_0,\ell_2)=(a,b)$，解出 $\ell_1=-(a+tb)/s$，得到

$$
\Phi_1\to\Phi_2:\quad [a:b]\longmapsto[a:-(a+tb)/s].
$$

在 $\Phi_2$ 中取 $(\ell_0,\ell_1)=(c,d)$，解出 $\ell_2=-(c+sd)/t$，因此

$$
\Phi_2\to\Phi_0:\quad [c:d]\longmapsto[d:-(c+sd)/t].
$$

依次代入，第一步得到 $[-su-tv:v]$，第二步得到 $[-su-tv:u]$，第三步得到 $[u:v]$。三步都由可逆的线性坐标变换诱导，因此允许任一分量为零。

</div>

<div data-mb-solution="tpg-join-section-answer" data-mb-for="tpg-join-section">

**解答 2.3。** 对 $P\ne Q$，连线经过 $P$，所以 $(P,j(P,Q))\in I$，且它在 $\pi_X$ 下投到 $P$。第一章定理 1.2 的连续性保证这是一条连续截面。取两条经过 $Q$ 的不同直线，在每条线上分别让 $P$ 趋近 $Q$，这时 $j(P,Q)$ 恒等于该直线。两条路径所给的极限不同，所以截面若连续延伸到 $Q$，它的第二坐标会有矛盾。

写 $L_Q=\delta(Q)$。由命题 2.2，令 $L=\delta(P)$，对偶旗的第二坐标是 $L$。第一坐标 $\delta^{-1}(j(P,Q))$ 是原连线的法向点；原连线的方程同时在 $P,Q$ 上消失，所以该法向点同时在 $L$ 与 $L_Q$ 上。两线互异，第一坐标必为 $m(L,L_Q)$。因此对偶截面是

$$
L\longmapsto (m(L,L_Q),L),\qquad L\ne L_Q.
$$

</div>

<div data-mb-solution="tpg-projective-loop-answer" data-mb-for="tpg-projective-loop">

**解答 2.4。** $(-\sin\pi s,\cos\pi s,0)$ 与 $(0,0,1)$ 是相互正交的单位向量，且都垂直于 $x_s$。故 $\|n_s\|^2=u^2+v^2>0$，并有 $\langle n_s,x_s\rangle=0$。连续的向量代表再通过商投影就得到连续的旗路径，改变 $(u,v)$ 的比例也不改变路径。在 $s=0,1$ 时，代表分别为 $(1,0,0)$ 和 $(-1,0,0)$，给出同一个射影点，所以基点路径闭合。相应的两条单位方向在两端分别为 $(e_1,e_2)$ 与 $(-e_1,e_2)$。故把首末旗都用基 $(e_1,e_2)$ 的法向坐标表示时，参数分别为 $[u:v]$ 与 $[-u:v]$。两者相同恰当 $2uv=0$，所以旗路径只在 $[u:v]=[1:0]$ 或 $[0:1]$ 时闭合。

</div>

<div data-mb-solution="tpg-orthogonal-frames-answer" data-mb-for="tpg-orthogonal-frames">

**解答 2.5。** 三列是正定向的标准正交基，所以 $a\perp c$，对应的点和线关联。坐标列的读取、取 $\flat$ 与取射影类均连续，故旗映射连续。给定 $([x],[\ell])\in I$，取 $a$ 为 $[x]$ 的单位代表、$c$ 为 $[\ell^\sharp]$ 的单位代表。它们正交，取 $b=c\times a$。于是 $a,b,c$ 正交且均为单位向量，有 $a\times b=c$，所以矩阵属于 $\mathrm{SO}(3)$，并送到给定旗。可见映射满射。

若两个正交矩阵给出同一面旗，其第一列与第三列分别只差符号。第二列也只能差符号，因为两者都在这两列的共同正交补中且是单位向量。两个行列式均为一，三个符号的积就必须等于一。反过来，右乘这样的对角矩阵只改变各列符号，旗保持相同。故映射的纤维恰是 $K$ 的右乘轨道。经商拓扑得到 $\mathrm{SO}(3)/K\to I$ 的连续双射。$\mathrm{SO}(3)$ 是欧氏空间中的闭有界集，故紧，其商亦紧。$I$ 为 Hausdorff，因此这个连续双射为同胚。

</div>
