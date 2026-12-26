# 习题解答

## 第一章　从单位坐标到邻近纤维

<div data-mb-solution="rpg-unit-normalization-answer" data-mb-for="rpg-unit-normalization">

**解答 1.1。** 在 $\mathbb F_3$ 中，$2^{-1}=2$ 且 $2^{-2}=1$，所以 $(2+\varepsilon)^{-1}=2-\varepsilon$。用它乘三个坐标，得到

$$
(\varepsilon,2+\varepsilon,1-\varepsilon)(2-\varepsilon)
=(2\varepsilon,1,2).
$$

第三项为 $2-3\varepsilon=2$。归一后的点为 $[2\varepsilon:1:2]$，约化为 $[0:1:2]$。向量 $(0,\varepsilon,\varepsilon)$ 虽非零，约化却为零，且其每个坐标均非单位。它不是原始向量，因此不能代表点。

</div>

<div data-mb-solution="rpg-kernel-normalization-answer" data-mb-for="rpg-kernel-normalization">

**解答 1.2。** 乘以 $1-\varepsilon$，得到归一化行向量 $(1,\varepsilon,-1+\varepsilon)$。核中第 $0$ 项满足 $x_0=-\varepsilon x_1+(1-\varepsilon)x_2$，故一组基为

$$
e_1-\varepsilon e_0,\qquad e_2+(1-\varepsilon)e_0.
$$

任取 $x_1,x_2\in R$，由二者按这两个系数线性组合便得到核中的唯一向量。$\mu$ 与 $\ell$ 的约化均为 $(1,0,-1)$。不过 $\mu(e_1-\varepsilon e_0)=-\varepsilon\ne 0$，所以两个核不同，两条线虽邻近而不相同。

</div>

<div data-mb-solution="rpg-chart-transition-answer" data-mb-for="rpg-chart-transition">

**解答 1.3。** 用第 $1$ 项的逆 $a^{-1}-\varepsilon a^{-2}b$ 乘所有坐标，得到

$$
\left[a^{-1}-\varepsilon a^{-2}b:1:
a^{-1}c+\varepsilon(a^{-1}d-a^{-2}bc)\right].
$$

两个一次系数因此为 $(-a^{-2}b,\ a^{-1}d-a^{-2}bc)$。固定 $a,c$，这是从 $(b,d)$ 出发的线性变换，矩阵对角项为 $-a^{-2}, a^{-1}$，且右上项为零，故行列式为 $-a^{-3}\ne0$。可以先从第一个系数恢复 $b$，再从第二个恢复 $d$。两个一次系数因此仍可独立指定。

</div>

<div data-mb-solution="rpg-lifted-incidence-answer" data-mb-for="rpg-lifted-incidence">

**解答 1.4。** 在第 $0$ 项归一后，所求直线具有形状 $[1:-1+\varepsilon b:1+\varepsilon c]$，其中 $b,c\in k$。把 $P$ 代入得到

$$
1+(-1+\varepsilon b)(1+2\varepsilon)+(1+\varepsilon c)\varepsilon
=\varepsilon(b-1).
$$

故过 $P$ 等价于 $b=1$，而 $c$ 可以任取。不同 $c$ 对应不同的归一代表。常数提升 $[1:-1:1]$ 与 $\bar P=[1:1:0]$ 约化关联，但将 $P$ 代入该线给 $-\varepsilon\ne0$，所以原环上不关联。

</div>

<div data-mb-solution="rpg-point-fiber-linear-map-answer" data-mb-for="rpg-point-fiber-linear-map">

**解答 1.5。** 对固定的非零 $p\in U$，命题 1.3 说明同一提升的 $v$ 可以换成 $v+tp$，而 $v+U$ 不变。所以 $p\mapsto v+U$ 决定了良定义的线性映射。若改用 $p'=ap$（$a\in k^\times$），点 $[p+\varepsilon v]$ 可取新代表 $ap+\varepsilon av$。在新代表下，指定 $p'\mapsto av+U$ 正是原线性映射在 $ap$ 处的值。其他常数项为 $p'$ 的代表也只将一次项加上 $p'$ 的倍数，故不改变映射。

反过来，给定线性映射 $\theta:U\to k^3/U$，选 $v$ 代表 $\theta(p)$，就可取点 $[p+\varepsilon v]$。改变 $v$ 的代表只会加上 $p$ 的倍数，仍得同一点。所以这个构造与原对应互逆，得到所求双射。

</div>

## 第二章　哪些点对仍然只有一条连线

<div data-mb-solution="rpg-nonneighbor-join-answer" data-mb-for="rpg-nonneighbor-join">

**解答 2.1。** 两点的约化为 $[1:0:1]$ 与 $[0:1:1]$，彼此不同。原代表的前两行组成的子式为 $1-\varepsilon^2=1$，所以定理 2.1 给出唯一连线。展开 $z\mapsto\det[x\ y\ z]$，得到行向量

$$
(-1+\varepsilon,\,-1,\,1).
$$

其约化是 $[-1:-1:1]$。与 $[0:1:0]$ 相交时，两个约化方程的第一项分别为 $-1,0$，且二者都非零，所以它们不同，交点唯一。从交点方程先得 $z_1=0$，再得 $z_2=(1-\varepsilon)z_0$。因此交点为 $[1:0:1-\varepsilon]$，其约化为 $[1:0:1]$。

</div>

<div data-mb-solution="rpg-neighbor-join-family-answer" data-mb-for="rpg-neighbor-join-family">

**解答 2.2。** 共同线需同时满足 $\ell_0+\varepsilon\ell_1=0$ 与 $\ell_0+\varepsilon\ell_2=0$。因此 $\ell_0$ 非单位，且 $\bar\ell_1=\bar\ell_2$。原始性要求后两者的共同常数项非零，于是 $\ell_2$ 是单位。将 $\ell_2$ 归一成 $1$，两式给出 $\ell_0=-\varepsilon,\ \ell_1=1+\varepsilon c$，其中 $c\in k$ 任取。故共同直线正是

$$
[-\varepsilon:1+\varepsilon c:1]\qquad(c\in k).
$$

对定理 2.2，取 $p=e_0,v=e_1,w=e_2$，差量为 $d=e_2-e_1$，与 $p$ 线性无关。同时消去 $p,d$ 的行向量成比例于 $(0,1,1)$，所以唯一约化连线为 $[0:1:1]$，与直接计算相同。

</div>

<div data-mb-solution="rpg-neighbor-normal-form-answer" data-mb-for="rpg-neighbor-normal-form">

**解答 2.3。** 取 $P=[p+\varepsilon v]$、$Q=[p+\varepsilon w]$，其中 $d=w-v$ 与 $p$ 线性无关。选 $z\in k^3$，把 $p,d$ 补成一组基，并令 $B=[p\ d\ z]$。取一个 $k$-线性映射 $N:k^3\to k^3$ 使 $Np=-v$，例如在新基上令 $Nd=Nz=0$。$I_3+\varepsilon N$ 在 $R$ 上可逆，其逆为 $I_3-\varepsilon N$。它把 $p+\varepsilon v$ 送到 $p$，把 $p+\varepsilon w$ 送到 $p+\varepsilon d$。所以

$$
M=B^{-1}(I_3+\varepsilon N)
$$

送所给点对到 $([1:0:0],[1:\varepsilon:0])$。直线应变为 $[\ell M^{-1}]$，因为 $(\ell M^{-1})(Mx)=\ell x$。$\bar M$ 可逆，故 $Mx$ 与 $\ell M^{-1}$ 仍分别是原始列向量和原始行向量，变换也与乘单位相容。因此点、线变换都良定义且保持关联。

</div>

<div data-mb-solution="rpg-finite-counts-answer" data-mb-for="rpg-finite-counts">

**解答 2.4。** 域上一条一维子空间有 $q-1$ 个非零向量，故域上射影点数是 $(q^3-1)/(q-1)=q^2+q+1$。域上线数相同，因为非零行向量也按非零标量取商。每个约化点或约化线的纤维由二维 $k$-空间参数化，故总点数和总线数各为 $q^2(q^2+q+1)$。同一个点的纤维去掉自己就有 $q^2-1$ 个不同的邻近点。

固定一点 $P$，过 $\bar P$ 的约化线由二维零化子的射影化参数化，有 $(q^2-1)/(q-1)=q+1$ 条。由命题 1.4，每条给出 $q$ 个经过 $P$ 的提升，因此每点有 $q(q+1)$ 个关联直线。数遍所有点，得到关联对总数 $q^3(q+1)(q^2+q+1)$。当 $q=2$，四个答案依次是 $28,28,3,168$。

</div>

<div data-mb-solution="rpg-three-neighbor-points-answer" data-mb-for="rpg-three-neighbor-points">

**解答 2.5。** 对任何共同直线 $\ell=\alpha+\varepsilon\beta$，先要求它经过 $P_0$，得到 $\alpha(p)=0$ 和 $\beta(p)=-\alpha(v_0)$。再分别减去它经过 $P_1,P_2$ 时的一次项等式，得到

$$
\alpha(v_1-v_0)=\alpha(v_2-v_0)=0.
$$

因此 $\alpha$ 要消去由 $p$ 和两个差量张成的子空间，其维数为 $1+r$。反过来，任何这样的非零 $\alpha$ 及满足 $\beta(p)=-\alpha(v_0)$ 的选择都会给出共同线。固定 $[\alpha]$ 后，$\beta$ 模 $k\alpha$ 的选择是一条仿射 $k$-直线，由命题 1.4 给出。

若 $r=0$，三个提升都相同，约化线是过 $[p]$ 的整束线，每条约化线都有一条仿射 $k$-直线的共同提升。若 $r=1$，所要消去的子空间二维，只有一个 $[\alpha]$ 可取，共同线由一条仿射 $k$-直线参数化。若 $r=2$，所要消去的子空间是 $k^3$，只能有 $\alpha=0$，故无共同线。取 $P_0=[1:0:0],P_1=[1:\varepsilon:0],P_2=[1:0:\varepsilon]$，两个差量的类分别为 $e_1+ke_0$ 与 $e_2+ke_0$，彼此线性无关，所以这是三个不同邻近点而没有共同直线的例子。

</div>
