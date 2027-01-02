# 习题解答

## 第一章

<div data-mb-solution="homotopy-outer-circle-answer" data-mb-for="homotopy-outer-circle">

**解答 1.1**　取

$$
H(x,t)=\left(1-t+\frac{2t}{\|x\|}\right)x\qquad(x\in A,\ t\in I).
$$

$A$ 中没有零点，所以公式连续。比例系数为正，因而 $\|H(x,t)\|=(1-t)\|x\|+2t$。这是 $\|x\|$ 与 $2$ 的凸组合，位于 $[1,2]$。在 $t=0$ 时 $H$ 是恒等映射，在 $t=1$ 时为 $x\mapsto 2x/\|x\|$。若 $x\in S_2$，则比例系数恒为 $1$。故同伦的末端映射为到 $S_2$ 的回缩，且整个同伦逐点固定 $S_2$。

</div>

<div data-mb-solution="homotopy-interval-endpoints-answer" data-mb-for="homotopy-interval-endpoints">

**解答 1.2**　若这样的 $r:I\to\{0,1\}$ 存在，与包含映射 $\{0,1\}\hookrightarrow\mathbb R$ 后复合，得到实值连续函数 $h$，满足 $h(0)=0$、$h(1)=1$。由中间值定理，存在 $t\in I$ 使 $h(t)=1/2$，与 $h(I)\subseteq\{0,1\}$ 矛盾。

</div>

<div data-mb-solution="homotopy-identity-cylinder-answer" data-mb-for="homotopy-identity-cylinder">

**解答 1.3**　从 $(X\times I)\amalg X$ 到 $X\times I$，第一分支上取恒等映射，第二分支上取 $x\mapsto(x,0)$。两个定义在被识别点上的取值一致，因而下降为连续映射 $M_{\operatorname{id}_X}\to X\times I$。逆映射取 $(x,s)\mapsto[x,s]$，由商映射在第一分支上的限制给出。两映射的复合在各等价类上的作用均为恒等，特别地 $j(x)=[x,0]$，所以 $j(X)$ 对应 $X\times\{0\}$。

</div>

<div data-mb-solution="homotopy-cone-two-points-answer" data-mb-for="homotopy-cone-two-points">

**解答 1.4**　在两个区间副本上分别定义

$$
(a,t)\longmapsto(\cos(\pi t),\sin(\pi t)),\qquad
(b,t)\longmapsto(\cos(\pi t),-\sin(\pi t)).
$$

将 $y$ 送到 $(1,0)$，将锥顶代表 $v$ 送到 $(-1,0)$。两个区间的 $t=0$ 都送到 $y$ 的像，$t=1$ 都送到 $v$ 的像。故公式下降为连续映射 $C_f\to S^1$。两个区间的内部与上下半圆去掉端点所得部分分别一一对应，故下降后的映射双射。$C_f$ 是两个闭区间与两个单点的有限不交并的商，因而紧。连续双射 $C_f\to S^1$ 把闭集送成 Hausdorff 空间中的紧集，因此是闭映射，逆映射连续。

</div>

[返回第一章练习](01_homotopy_and_deformation_retracts.md#练习)

## 第二章

<div data-mb-solution="fundamental-group-basepoint-paths-answer" data-mb-for="fundamental-group-basepoint-paths">

**解答 2.1**　令 $c=[\bar v*u]\in\pi_1(X,y)$，则 $c^{-1}=[\bar u*v]$。按照从左至右的路径拼接约定，对任意 $[\alpha]\in\pi_1(X,x)$，有

$$
c\,\Phi_u([\alpha])\,c^{-1}
=[\bar v*u*\bar u*\alpha*u*\bar u*v]
=[\bar v*\alpha*v]
=\Phi_v([\alpha]).
$$

中间两处 $u*\bar u$ 均由命题 2.1 端点固定同伦于以 $x$ 为基点的常值路径。用于共轭的 $c$ 以 $y$ 为基点。

</div>

<div data-mb-solution="fundamental-group-product-answer" data-mb-for="fundamental-group-product">

**解答 2.2**　任意一条环路 $\gamma:I\to X\times Y$ 的两个坐标是以 $x,y$ 为基点的环路。反过来，对这样的环路 $\alpha,\beta$，$s\mapsto(\alpha(s),\beta(s))$ 是一条以 $(x,y)$ 为基点的环路。若两个坐标中分别有端点固定同伦，取两同伦的乘积，得到积空间中的端点固定同伦。若已给定积空间里的端点固定同伦，与两个投影分别复合得到各坐标的端点固定同伦。因此两个对应诱导同伦类集合上的互逆映射，且路径拼接的公式与逐坐标取投影交换，故是群同构。

令 $X,Y$ 均为圆，第二章已证每个坐标的基本群为 $\mathbb Z$，所以 $\pi_1(S^1\times S^1)\cong\mathbb Z\times\mathbb Z$。两个坐标的整数分别记录在相应圆的生成环路上的指数。

</div>

<div data-mb-solution="fundamental-group-four-edges-answer" data-mb-for="fundamental-group-four-edges">

**解答 2.3**　按照第二章的开集取法，$G_4$ 相应的两个开集均可缩，其交集有四个道路连通分支。推论 2.6 给出三个自由生成元 $L_2=[P_2*\bar P_1]$、$L_3=[P_3*\bar P_1]$、$L_4=[P_4*\bar P_1]$，不存在除群公理所蕴含关系以外的生成元关系。将 $L_2,L_3,L_4$ 分别送到置换群 $S_3$ 中的 $(12),(23),\operatorname{id}$，由自由群的性质得到一个群同态。$(12)\circ(23)$ 把 $1$ 送到 $2$，而 $(23)\circ(12)$ 把 $1$ 送到 $3$。两个置换不交换，因此 $L_2$ 与 $L_3$ 也不交换。

</div>

<div data-mb-solution="fundamental-group-cylinder-answer" data-mb-for="fundamental-group-cylinder">

**解答 2.4**　$j,r$ 分别把 $y,j(y)$ 送到 $j(y),y$，其中 $rj=\operatorname{id}_Y$。故 $r_*\circ j_*$ 是 $\pi_1(Y,y)$ 的恒等。命题 1.4 中从 $\operatorname{id}_{M_f}$ 到 $jr$ 的同伦固定 $j(Y)$。对一条以 $j(y)$ 为基点的环路，将该同伦与环路的参数映射复合，在环路参数的两端都恒等于 $j(y)$。所以 $(jr)_*$ 是 $\pi_1(M_f,j(y))$ 的恒等。这给出 $j_*\circ r_*=\operatorname{id}$，两个诱导同态互逆。

</div>

[返回第二章练习](02_fundamental_group_and_van_kampen.md#练习)

## 第三章

<div data-mb-solution="cover-circle-action-answer" data-mb-for="cover-circle-action">

**解答 3.1**　令 $j$ 对应纤维点 $\exp(2\pi i j/m)$。次数为 $k$ 的标准环路为 $t\mapsto\exp(2\pi i kt)$。从第 $j$ 个点出发的提升是 $t\mapsto\exp(2\pi i (j+kt)/m)$，因为取 $m$ 次方得到原环路。终点对应 $j+k$ 模 $m$。任意次数为 $k$ 的环路与这条标准环路端点固定同伦，所以由命题 3.3 得到同一终点。

</div>

<div data-mb-solution="cover-torus-diagonal-answer" data-mb-for="cover-torus-diagonal">

**解答 3.2**　对任何足够短的开弧 $U\subseteq S^1$，可在 $U$ 上选两个连续平方根。若目标为 $(u,v)\in U\times S^1$，则对每个平方根 $z$ 有唯一 $w=v/z$。这两个连续局部逆分别定义在原像中的两个开覆盖片上，因为 $z$ 位于 $z\mapsto z^2$ 的两张开片之一。所以 $P$ 为二重覆盖。对两个坐标环路，其像在两个坐标上的次数向量分别为 $(2,1)$ 和 $(0,1)$。像子群由这两个向量生成，即 $2\mathbb Z\times\mathbb Z$。

</div>

[返回第三章练习](03_covering_spaces.md#练习)

## 第四章

<div data-mb-solution="cw-cylinder-extension-answer" data-mb-for="cw-cylinder-extension">

**解答 4.1**　在 $(0,1)$ 处，$\lambda=2$，像为 $(0,0)$。在 $(3/4,1)$ 处，$\lambda=4/3$，像为 $(1,2/3)$。若 $|x|>0$，比较两个阈值。$1/|x|\le 2/(2-t)$ 等价于 $|x|\ge (2-t)/2$，此时像点位于侧面；相反的不等式下像点位于底面。等号成立时两个阈值相等，像在底面的端点。

</div>

<div data-mb-solution="cw-sphere-cell-answer" data-mb-for="cw-sphere-cell">

**解答 4.2**　在圆盘内部用 $u=x/(1-\|x\|)$，其逆为 $x=u/(1+\|u\|)$。令立体投影的逆为

$$
u\longmapsto \frac{(2u,\|u\|^2-1)}{1+\|u\|^2}\in S^n.
$$

当 $\|x\|\to1$，有 $\|u\|\to\infty$，像的前 $n$ 个坐标趋于零，末坐标趋于 $1$，且这一结论与方向无关。故可在全部边界点定义映射值为北极，从而连续延拓。所得映射经商给出 $D^n/S^{n-1}\to S^n$ 的连续双射。定义域紧且值域 Hausdorff，故为同胚。

</div>

[返回第四章练习](04_cw_complexes_and_cofibrations.md#练习)

## 第五章

<div data-mb-solution="singular-chain-constant-edge-answer" data-mb-for="singular-chain-constant-edge">

**解答 5.1**　设 $\sigma:\Delta^2\to X$ 常值为 $x$。三个面限制均为常值路径 $c_x$，所以 $\partial\sigma=c_x-c_x+c_x=c_x$。因此常值路径是边界，在 $H_1(X)$ 中为零。

</div>

<div data-mb-solution="singular-homology-components-answer" data-mb-for="singular-homology-components">

**解答 5.2**　由两个道路连通分支得 $H_0(X)=\mathbb Z^2$。设 $x,y$ 分别属于两个区间，则 $[x]-[y]$ 生成总系数为零的子群 $\widetilde H_0(X)=\mathbb Z$。每条奇异单纯形的像连通，故包含于一个区间内，其边界的各项亦具有同样性质。因此奇异链复形为两个区间的奇异链复形直和。两者分别可缩，故 $H_1(X)=0$。

</div>

[返回第五章练习](05_singular_homology.md#练习)

## 第六章

<div data-mb-solution="relative-interval-ends-answer" data-mb-for="relative-interval-ends">

**解答 6.1**　区间的正次同调群为零，$H_0(I)=\mathbb Z$。$A$ 的同调仅在零次非零，且 $H_0(A)=\mathbb Z^2$。因而长正合列给出

$$
0\to H_1(I,A)\xrightarrow{\partial_*}\mathbb Z^2
\xrightarrow{(a,b)\mapsto a+b}\mathbb Z\to H_0(I,A)\to0.
$$

所以 $H_0(I,A)=0$，$H_1(I,A)=\mathbb Z$，更高次数的相对同调群均为零。路径 $t\mapsto t$ 的边界为 $[1]-[0]$，生成中间加法同态的核，因此该路径给出 $H_1(I,A)$ 的生成元。

</div>

<div data-mb-solution="relative-circle-mv-answer" data-mb-for="relative-circle-mv">

**解答 6.2**　两个开弧 $U,V$ 都可缩，故约化 Mayer–Vietoris 序列的相应片段为

$$
0\longrightarrow\widetilde H_1(S^1)
\xrightarrow{\partial_*}\widetilde H_0(U\cap V)
\longrightarrow 0.
$$

在交集的两个道路连通分支中各取一点 $p,q$。在 $U$ 中选取从 $p$ 到 $q$ 的路径 $u$，在 $V$ 中选取从 $q$ 到 $p$ 的路径 $v$。链 $u+v$ 为闭链，连接像由 $\partial u$ 给出，即 $[q]-[p]$。该零次同调类之差生成 $\widetilde H_0(U\cap V)$，故该环路的同调类为圆的一次同调群的生成元。

</div>

[返回第六章练习](06_relative_homology_and_excision.md#练习)

## 第七章

<div data-mb-solution="cellular-degree-m-answer" data-mb-for="cellular-degree-m">

**解答 7.1**　所给附着映射将圆的生成环路映为 $m$ 次绕行。由第七章的拼接等式，它在 $H_1(S^1)$ 上的作用为乘 $m$。胞腔复形为 $\mathbb Z\xrightarrow{m}\mathbb Z\xrightarrow{0}\mathbb Z$，依次在次数 $2,1,0$。若 $m=0$，$H_1$ 与 $H_2$ 都为 $\mathbb Z$。若 $m\ne 0$，$H_1=\mathbb Z/m\mathbb Z$，$H_2=0$。

</div>

<div data-mb-solution="cellular-graph-r-answer" data-mb-for="cellular-graph-r">

**解答 7.2**　每条边从 $a$ 到 $b$ 定向，故每个列向量都是 $(-1,1)^\mathsf{T}$，两个行分别对应 $a,b$。核由系数和为零的向量组成，一组基是 $e_j-e_1$，$2\le j\le r$。不存在二次胞腔，所以这也是 $H_1(G_r)$ 的基。第二章的环路先沿第 $j$ 条边再反向沿第一条返回，产生的胞腔 1 链正是 $e_j-e_1$。

</div>

[返回第七章练习](07_cellular_homology.md#练习)

## 第八章

<div data-mb-solution="cohomology-moore-space-answer" data-mb-for="cohomology-moore-space">

**解答 8.1**　该空间的整数系数同调群为 $H_0=\mathbb Z$、$H_1=\mathbb Z/m$、$H_2=0$。因 $\operatorname{Ext}^1(\mathbb Z,A)=0$，定理 8.1 给出 $H^1(X;A)\cong\operatorname{Hom}(\mathbb Z/m,A)$。代入 $A=\mathbb Z$ 得零，代入 $A=\mathbb Z/m$ 得 $\mathbb Z/m$。对二次整系数上同调，求值目标 $\operatorname{Hom}(H_2,\mathbb Z)$ 为零，所以 $H^2(X;\mathbb Z)=\operatorname{Ext}^1(\mathbb Z/m,\mathbb Z)=\mathbb Z/m$，末一等式由乘 $m$ 的自由分解得到。

</div>

<div data-mb-solution="cohomology-torus-kunneth-answer" data-mb-for="cohomology-torus-kunneth">

**解答 8.2**　圆的同调在次数 $0,1$ 均为 $\mathbb Z$，其余为零。因此所有 Künneth 式中的 $\operatorname{Tor}_1$ 项为零。两个零次同调群的张量积给出 $H_0=\mathbb Z$。一次同调由次数对 $(1,0)$ 和 $(0,1)$ 对应的两个张量项给出，故 $H_1=\mathbb Z^2$。次数对 $(1,1)$ 对应的张量项是二次同调的唯一非零项，得到 $H_2=\mathbb Z$。

</div>

<div data-mb-solution="cohomology-bockstein-attachment-parity-answer" data-mb-for="cohomology-bockstein-attachment-parity">

**解答 8.3**　胞腔微分从次数二到次数一为乘 $m$，故 $H_1(X_m)=\mathbb Z/m$。由泛系数公式，$H^1(X_m;A)=\operatorname{Hom}(\mathbb Z/m,A)$。当 $4\mid m$ 时，可取将生成元映为模四的 $1$ 的同态，模二化后得到 $u$。于是 $\beta(u)=0$，故 $u^2=0$。当 $m\equiv2\pmod 4$ 时，该同态在生成元处的取值只能为模四的 $0$ 或 $2$，约化后均为零。由长正合列，$\beta(u)\ne0$，故 $u^2$ 非零。这两种偶数情形的模二胞腔微分均为零，而其杯平方不同。

</div>

[返回第八章练习](08_cohomology_and_products.md#练习)

## 第九章

<div data-mb-solution="duality-orientation-sign-answer" data-mb-for="duality-orientation-sign">

**解答 9.1**　反转定向使每个有向顶维单纯形的系数变号，故基本类变为 $-[M]$。帽积关于第二个变量线性，所以各次数的对偶同构均乘以 $-1$。例如环面上横向上同调类 $u$ 在原定向下对应于正向纵向环路的同调类；反转定向后则对应其相反类。

</div>

<div data-mb-solution="duality-even-rank-answer" data-mb-for="duality-even-rank">

**解答 9.2**　令 $B(u,v)=\langle u\smile v,[M]\rangle$。由杯积的分次交换性，该有理双线性形式反对称。对任意非零 $u$，由定理 9.3 得非零的 $u\frown[M]\in H_1(M;\mathbb Q)$。有理系数求值诱导一次上同调到一次同调对偶空间的同构，这可由定理 8.1 的证明对域系数的相应版本得到。故存在 $v$ 使 $B(u,v)=\langle v,u\frown[M]\rangle\ne0$。所以该反对称形式非退化。设矩阵大小为 $d$，则 $\det B=\det B^\mathsf{T}=\det(-B)=(-1)^d\det B$。因行列式在有理数域中非零，故 $d$ 为偶数。

</div>

[返回第九章练习](09_orientation_and_duality.md#练习)

## 第十章

<div data-mb-solution="fibration-product-boundary-answer" data-mb-for="fibration-product-boundary">

**解答 10.1**　设 $F$ 的基点是 $f_0$，则 $B$ 中的保基点立方体映射 $\beta$ 可提升为 $u\mapsto(\beta(u),f_0)$。顶面映为基点，所以连接同态为零。任意从立方体到 $B\times F$ 的保基点映射由两个分量的保基点映射唯一确定，相对边界的同伦也由两个分量的相对边界同伦确定，沿第一参数坐标的拼接与分量投影交换。因此 $\pi_n(B\times F)\cong\pi_n(B)\times\pi_n(F)$。

</div>

<div data-mb-solution="fibration-null-section-answer" data-mb-for="fibration-null-section">

**解答 10.2**　对任意带基点立方体 $\beta:I^n\to B$，可取提升 $s\beta$。该提升在整个边界上取值为 $e$，故顶面代表纤维中的零同伦类。连接同态与所取提升无关，于是 $\partial[\beta]=0$。等价地，$p_*s_*=\operatorname{id}$，由正合性得 $\ker\partial=\pi_n(B,b)$。

</div>

[返回第十章练习](10_higher_homotopy_and_fibrations.md#练习)

## 第十一章

<div data-mb-solution="whitehead-weak-contractible-answer" data-mb-for="whitehead-weak-contractible">

**解答 11.1**　映射 $X\to *$ 诱导道路连通分支的双射，并且在每个正次同伦群上诱导零群到零群的同构。由 Whitehead 定理，它是同伦等价，因此 $X$ 可缩。CW 条件保证在已指定低维骨架的同伦后沿特征圆盘逐层构造延拓，再由弱拓扑验证逐层所得同伦的整体连续性。

</div>

<div data-mb-solution="hurewicz-sphere-generator-answer" data-mb-for="hurewicz-sphere-generator">

**解答 11.2**　Hurewicz 同态按定义把 $[\operatorname{id}_{S^n}]$ 送到球面的定向基本类。该类生成 $H_n(S^n)=\mathbb Z$。由胞腔逼近，$S^n$ 是 $(n-1)$ 连通的，故定理 11.4 给出 Hurewicz 同构。若自映射的同调度数为零，则它将基本类送到零。若自映射保基点，由 Hurewicz 同构可知其带基点同伦类为零；若未保持预先选定的基点，则以源基点在该映射下的像为目标基点，同一 Hurewicz 同构仍适用。因此任意度数为零的球面自映射均同伦于常值映射。

</div>

[返回第十一章练习](11_whitehead_hurewicz_and_postnikov.md#练习)

## 第十二章

<div data-mb-solution="serre-hopf-coefficients-answer" data-mb-for="serre-hopf-coefficients">

**解答 12.1**　模 $2$ 的 $E^2$ 页在 $(0,0),(2,0),(0,1),(2,1)$ 各有一个 $\mathbb F_2$。唯一可能非零的微分为 $d_2:E^2_{2,0}\to E^2_{0,1}$。总空间 $S^3$ 的 $H_1,H_2$ 均为零，故该微分的核与余核均为零，因而为同构。稳定页上仅 $(0,0),(2,1)$ 非零，各同构于 $\mathbb F_2$。

</div>

<div data-mb-solution="serre-rotation-torus-answer" data-mb-for="serre-rotation-torus">

**解答 12.2**　旋转通过 $z\mapsto e^{it\theta}z$ 与恒等映射同伦，故在纤维同调上的输运为恒等。两行都在 $p=0,1$ 各有一个 $\mathbb Z$，因为底空间为圆。没有 $r\ge2$ 的微分，故总次数 $0,2$ 各只有一个 $\mathbb Z$。总次数一对应的过滤给出短正合列 $0\to\mathbb Z\to H_1\to\mathbb Z\to0$，取右端自由阿贝尔群生成元的一个提升即可构造分裂截面。因此 $H_1=\mathbb Z^2$。

</div>

<div data-mb-solution="serre-three-edge-local-coefficients-answer" data-mb-for="serre-three-edge-local-coefficients">

**解答 12.3**　以各有向边在其起点的系数作为边坐标。第一、第二条边的终点系数由恒等输运给出，第三条边的终点系数须经 $T_q$ 输运。故 $A_q^3\to A_q^3$ 的边界为

$$
(a_0,a_1,a_2)\longmapsto(T_q a_2-a_0,\ a_0-a_1,\ a_1-a_2).
$$

闭链条件要求三个边坐标相等，且该系数被 $T_q$ 固定，所以 $E^2_{1,q}=\ker(T_q-1)$。为计算余核，先对前两条边的边界像取商，因而三个顶点的系数群副本被识别为同一群。第三条边的边界在这个商上是 $(T_q-1)a_2$，故 $E^2_{0,q}=\operatorname{coker}(T_q-1)$。第二页只有两列，故后续微分均为零。

</div>

[返回第十二章练习](12_serre_spectral_sequence.md#练习)

## 第十三章

<div data-mb-solution="simplicial-interval-realization-answer" data-mb-for="simplicial-interval-realization">

**解答 13.1**　一个 $m$ 单纯形是 $\alpha:[m]\to[1]$。由几何实现的等价关系，$[\alpha,t]=[\operatorname{id}_{[1]},\alpha_*t]$。因此 $[\alpha,t]\mapsto\alpha_*t\in\Delta^1$ 是连续映射，其逆为 $u\mapsto[\operatorname{id}_{[1]},u]$，逆连续性由定义商映射在对应单纯形上的限制给出。两个顶点单纯形分别映至 $\Delta^1$ 的两个端点，恒等 1 单纯形的特征映射覆盖整个闭区间。

</div>

<div data-mb-solution="simplicial-nerve-nonkan-answer" data-mb-for="simplicial-nerve-nonkan">

**解答 13.2**　取顶点次序 $(0,1,0)$，令边 $01$ 为 $0\to1$，边 $02$ 为 $0$ 的恒等箭头。这定义了一个缺边 $12$ 的外角。若该角可填，则须存在态射 $1\to0$，但该有序范畴中不存在此态射。另一方面，2 维内角只给两条首尾相接的箭头，取复合即可唯一填充。故该例的内角均可填充，但存在不可填充的外角。

</div>

[返回第十三章练习](13_simplicial_sets_and_realization.md#练习)

## 第十四章

<div data-mb-solution="homotopy-pullback-omega-sphere-answer" data-mb-for="homotopy-pullback-omega-sphere">

**解答 14.1**　同伦拉回为 $\Omega S^2$。引理 14.1 将带基点映射 $I\to\Omega S^2$ 识别为在整个正方形边界取球面基点的映射，因此 $\pi_1(\Omega S^2,c)\cong\pi_2(S^2)$。由 Hopf 纤维化的长正合列或第十一章的 Hurewicz 计算，后一个群为 $\mathbb Z$。

</div>

<div data-mb-solution="homotopy-pushout-sphere-answer" data-mb-for="homotopy-pushout-sphere">

**解答 14.2**　公式 $(x,t)\mapsto(\sin(\pi t)x,\cos(\pi t))$ 在 $t=0$ 取北极，在 $t=1$ 取南极，因而与双映射柱的等价关系相容。对任一非极点，末坐标唯一确定 $t\in(0,1)$，前 $n$ 个坐标除以 $\sin(\pi t)$ 唯一给出 $x$。所以诱导映射连续且双射。双映射柱是紧空间的商，$S^n$ 为 Hausdorff 空间，故是同胚。

</div>

[返回第十四章练习](14_homotopy_limits_and_colimits.md#练习)

## 第十五章

<div data-mb-solution="spectra-sphere-stable-range-answer" data-mb-for="spectra-sphere-stable-range">

**解答 15.1**　对 $S^\ell$ 取 Freudenthal 定理中的 $r=\ell$。同构条件为 $\ell+3<2\ell-1$，即 $\ell>4$，故 $\ell\ge5$ 可用。在这些层之后，序列中的每个箭头都是同构，该尾部在指标集中余终，所以稳定群可用任一满足该条件的层计算。

</div>

<div data-mb-solution="spectra-moore-field-answer" data-mb-for="spectra-moore-field">

**解答 15.2**　将 Moore 谱的余纤维序列与 $H\mathbb F_p$ 作楔积后，只在次数 $0$ 有两个非零项 $\,\mathbb F_p\xrightarrow{m}\mathbb F_p\,$ 参与。令 $C=H\mathbb F_p\wedge M_m$，则 $\pi_1(C)$ 为该同态的核，$\pi_0(C)$ 为其余核，其余次数的群均为零。若 $p\mid m$，这两个群各为 $\mathbb F_p$；若 $p\nmid m$，乘 $m$ 可逆，所以所有稳定同伦群为零。

</div>

[返回第十五章练习](15_suspension_and_spectra.md#练习)

## 第十六章

<div data-mb-solution="generalized-sphere-shift-answer" data-mb-for="generalized-sphere-shift">

**解答 16.1**　球面以唯一 0 胞腔为基点，并有唯一 $d$ 胞腔。约化胞腔链的谱序列因此只有 $p=d$ 一列，$E^1_{d,q}=\pi_q(E)$。不存在可能非零的微分，总次数 $n$ 也只有一个过滤商，故 $\widetilde E_n(S^d)\cong\pi_{n-d}(E)$。用 $S^d=\Sigma^d S^0$ 与悬挂同构，即得相同结果。

</div>

<div data-mb-solution="generalized-moore-coprime-answer" data-mb-for="generalized-moore-coprime">

**解答 16.2**　$q=0$ 行为 $\mathbb Z/\ell\xrightarrow{m}\mathbb Z/\ell$，其中 $m$ 与 $\ell$ 互素，故该箭头为同构，$E^2_{1,0}=E^2_{2,0}=0$。总次数一仅有零行的 $(1,0)$ 项，所以 $\widetilde{(M_\ell)}_1(P_m)=0$。总次数二还涉及 $(1,1)$ 项。第 16.3 节用 $\pi_j(M_\ell)$ 被 $\ell^2$ 消去说明乘 $m$ 在每一行都可逆，故进一步得到所有次数均为零。

</div>

<div data-mb-solution="ahss-moore-split-comparison-answer" data-mb-for="ahss-moore-split-comparison">

**解答 16.3**　$\pi_0 E'=\pi_1 E'=\mathbb F_2$，两个相关系数行的胞腔边界同态均为零。故 $E^\infty_{1,1}=E^\infty_{2,0}=\mathbb F_2$，与 $M_2$ 系数在总次数二的稳定项相同。谱楔积保持有限楔和，对两个系数谱分别计算广义同调，得到 $\widetilde E'_2(P)=\widetilde H_2(P;\mathbb F_2)\oplus\widetilde H_1(P;\mathbb F_2)\cong(\mathbb Z/2)^2$。一骨架在第一分量的二次同调为零，在第二分量的一次同调上给出同构，因此第二分量对应于较低的过滤层。这个短正合列由第一分量给出截面，$M_2$ 系数的短正合列则由 $\mathbb Z/4$ 给出非分裂扩张。两种情形的稳定页具有相同过滤商。

</div>

[返回第十六章练习](16_generalized_homology_and_ahss.md#练习)

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解答 17.1。** $T=-1$ 时微分为乘 $-2$。它的核为零，像为 $2\mathbb Z$，故 $H_1=0$、$H_0\cong\mathbb Z/2$。$T=1$ 时微分为零，故 $H_0,H_1$ 都为 $\mathbb Z$。两种链复形都只有这两个次数，没有其他非零同调。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解答 17.2。** 记标准基为 $e_1,e_2$。$T-\mathrm{id}$ 作用为 $(a,b)\mapsto(b,0)$，故核为一次链中的 $\mathbb Ze_1$，像为零次链中的 $\mathbb Ze_1$。因此 $H_1\cong\mathbb Z$ 由 $e_1$ 的循环生成，$H_0\cong\mathbb Z$ 由陪集 $[e_2]$ 生成；两个代表元分别属于不同次数的链群。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解答 17.3。** 两个一胞腔分别对应边界系数 $T_1-\mathrm{id}=-2$ 与 $T_2-\mathrm{id}=0$，所以 $d_1:\mathbb Z^2\to\mathbb Z$ 是 $(a,b)\mapsto -2a$。它的核由第二条边的单位系数生成，给出 $H_1\cong\mathbb Z$；它的像是 $2\mathbb Z$，给出 $H_0\cong\mathbb Z/2$。没有更高胞腔。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解答 17.4。** 设提升顶点为 $v$，旧边界为 $\partial b=v(t-1)$。右线性给出 $\partial(b\cdot t^j)=v(t-1)t^j$，因此在新提升坐标下，微分是 $d'_1=(T-\mathrm{id})T^j$。从新坐标到旧坐标，次数一的映射是 $T^j$、次数零的映射是恒等，因为 $(b\cdot t^j)\otimes m=b\otimes T^jm$。等式 $d_1T^j=d'_1$ 说明该方块交换，且两竖直映射都可逆，故这是链同构。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解答 17.5。** 原链的 $H_1=\ker(2:\mathbb Z\to\mathbb Z)=0$，所以先取同调再张量得到 $H_1\otimes_{\mathbb Z}\mathbb Z/2=0$。先作张量积则得零微分 $\mathbb Z/2\to\mathbb Z/2$，其一次同调为 $\mathbb Z/2$。虽然链模都是自由模，原链的 $H_0=\mathbb Z/2$ 并不投射：若 $\mathbb Z\to\mathbb Z/2$ 的商映射有截面，截面的像须含有阶为二的元素，而 $\mathbb Z$ 没有这样的元素。因此引理中同调模的投射性假设不可省略。

</div>

[返回第十七章习题](17_local_coefficients_and_equivariant_cellular_chains.md#习题)

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解答 18.1。** 普通链为 $\mathbb Z\xrightarrow{2}\mathbb Z\xrightarrow{0}\mathbb Z$，其中按次数二、一、零排列。故按次数 $0,1,2$ 排列的同调群为 $(\mathbb Z,\mathbb Z/2,0)$：第一项是零映射的余核，第二项是 $\mathbb Z/2\mathbb Z$，第三项是乘 $2$ 的核。符号链为 $\mathbb Z\xrightarrow{0}\mathbb Z\xrightarrow{2}\mathbb Z$，同次序的结果为 $(\mathbb Z/2,0,\mathbb Z)$；顶维不存在更高次胞腔的边界。高次在两种情形都为零。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解答 18.2。** 对径映射在 $S^3$ 上的次数为 $(-1)^4=1$，故定向局部系数是普通整系数。其次数 $3,2,1$ 的微分依次为 $0,2,0$，故 $H_3\cong H_0\cong\mathbb Z$，$H_2=0$，$H_1\cong\mathbb Z/2$。符号系数的微分依次为 $2,0,2$，得 $H_3=0$，$H_2\cong\mathbb Z/2$，$H_1=0$，$H_0\cong\mathbb Z/2$。高于三次均为零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解答 18.3。** 在 $\mathbb F_2$ 中两种作用相同，且 $2=0$，每个微分为零。故在 $0\le j\le n$ 范围内各次同调群均为 $\mathbb F_2$。在 $\mathbb F_3$ 中乘 $2$ 可逆；对于任何中间次数，或该次边界同态可逆、核为零，或下一次边界同态可逆、像为整个链群，因此中间同调全部为零。平凡作用下一次微分为零，故 $H_0=\mathbb F_3$；顶次仅在 $n$ 奇时为 $\mathbb F_3$。符号作用下一次微分乘 $2$，故 $H_0=0$；顶次仅在 $n$ 偶时为 $\mathbb F_3$。高于 $n$ 的次数在各情形都为零。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解答 18.4。** 标准球面包含 $S^2\hookrightarrow S^3$ 与对径变换交换，因而诱导同一符号模的张量积链复形之间的链映射；一次和二次等共有胞腔按相同的提升和定向取基，包含映射在这些次数的胞腔链坐标下为恒等。符号二次微分为零。源空间没有三次胞腔，所以二次同调为 $\mathbb Z$；目标空间新添的三次微分是乘 $2$，故二次生成元的偶数倍为边界。诱导映射就是 $\mathbb Z\to\mathbb Z/2$ 的取余。右侧定向系数是平凡的，限制到左侧也仍是平凡的；它并非源所用的符号系数。把右侧换成定向系数则不再满足系数系统沿包含映射相容的条件，不能用原链图计算。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解答 18.5。** 若连续两个微分都用 $1+\tau$，复合在群环中为 $(1+\tau)^2=2(1+\tau)\ne0$。这确实非零，因为 $1,\tau$ 是群环的两个整线性基向量；在普通整系数模上的作用为乘 $4$。真正反转第 $j$ 个 $e_j$ 的定向，是将第 $j$ 次的坐标乘 $-1$，其对径像的定向亦反转。进入和离开该次数的微分矩阵因此均乘以整体负号（若某一侧不存在则无该项），其复合仍为零。新旧坐标链在第 $j$ 次取负、其他次数取恒等给出链同构。

</div>

[返回第十八章习题](18_projective_space_and_twisted_orientation_homology.md#习题)

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**1.** 两个坐标分别有两个和三个原像，故覆盖次数六。$H_0$ 上 $p_*$ 恒等，$\tau_p$ 乘六。$H_1$ 上以两个坐标圈为基，$p_*$ 为 $\operatorname{diag}(2,3)$；由 $p_*\tau_p=6I$，得 $\tau_p=\operatorname{diag}(3,2)$。$H_2$ 上每层保持给定定向，覆盖度数为六（也可对 $H_1$ 取外平方），所以 $p_*$ 乘六、$\tau_p$ 为恒等。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**2.** 总空间同调为 $H_k(B;R)^{\oplus d}$。每条底单形在每个副本上恰有一个提升，故 $\tau_p(y)=(y,\ldots,y)$；每个副本均由恒等映射投影到底空间，所以 $p_*$ 将各项相加。两个同态的复合为 $d\,y$，与总空间是否连通无关。正则覆盖的后续群平均定理另用了连通假设；此处只利用全部提升之和。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**3.** 对一个底空间单纯形 $\sigma$ 选一个顶点。要确定复合覆盖的一个提升，只需选取该顶点在最高层的一个原像；逐层提升则依次选它在中间各层的相容原像，最后选最高层原像。每个最高层点依次经各覆盖映射投影，唯一确定一列相容选择。反之，任一相容选择的最后一项就是最高层原像，决定唯一提升，所以对应是双射，不存在重复计数。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**4.** 对径映射在球面上由 $\mathbb R^{n+1}$ 的 $-I$ 限制，度是 $\det(-I)$ 的符号 $(-1)^{n+1}$。因而它在 $H_0(S^n;\mathbb Q)$ 恒等，在顶维同调按该符号乘，其他正维同调为零。$2$ 在 $\mathbb Q$ 中可逆，定理 19.2 给底空间零维为 $\mathbb Q$；当 $n$ 为奇数，顶维另有 $\mathbb Q$，当 $n$ 为偶数，所有正维有理同调都为零。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**5.** 覆盖变换为圆周旋转，同伦于恒等，所以整个 $H_1(S^1;\mathbb F_\ell)\cong\mathbb F_\ell$ 均由覆盖变换固定。覆盖映射诱导的同态在整数系数乘 $\ell$，模 $\ell$ 变成零；整系数转移为恒等，模 $\ell$ 仍为恒等。于是不变子群到基空间的 $\pi_*$ 仍是零，不是同构，因为此时 $1/\ell$ 在系数域中不存在。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**1.** 每个零维单形有 $d$ 个提升，常数上链一在每个提升都取一，故 $\operatorname{Tr}_p(1)=d$。若 $d\ne1$ 在所用系数环中成立，这已经排除含幺环同态。投影公式只保证 $\operatorname{Tr}_p(p^*a\smile b)=a\smile\operatorname{Tr}_p b$，例如令 $b=1$ 给 $\operatorname{Tr}_p p^*a=d a$；并不允许把任意两个总空间因子都拆成两个转移同态值的乘积。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**2.** 拉回在三个坐标一次生成元上分别乘 $2,3,5$，故在 $a\smile b$ 上乘六，在 $a\smile b\smile c$ 上乘三十。覆盖次数三十，并且在整系数上 $\operatorname{Tr}_p p^*=30\,\mathrm{id}$。二次上同调群无挠，因此由 $6\operatorname{Tr}_p(a\smile b)=30(a\smile b)$ 得转移乘五；顶维同理得到 $\operatorname{Tr}_p(a\smile b\smile c)=a\smile b\smile c$。等式右边的生成元属于底空间，左边的输入属于总空间。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**3.** $x$ 坐标平移半圈，故无点固定，且两次作用为恒等，所以是二阶群的自由作用。记总空间一次类为 $a,b,c$，它们分别变为 $a,-b,-c$。由于环面有理上同调是这三个一次类的外代数，不变子环按次数排列的基为
$$
1,\quad a,\quad b\smile c,\quad a\smile b\smile c,
$$
更高次为零。由定理 20.2，底空间环由一次类 $A$ 和二次类 $B$ 生成，拉回分别为 $a$ 和 $b\smile c$，满足 $A^2=B^2=0$，而 $A\smile B$ 生成三次群。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**4.** 此平均投影为 $\tfrac12(\mathrm{id}+\gamma^*)$。$b,c$ 都变号，平均各为零；然而 $b\smile c$ 变为 $(-b)\smile(-c)=b\smile c$，平均后仍是同一个非零类。故两因子平均后的乘积为零，而两因子乘积的平均值非零，投影不保乘法。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**5.** 次数一的拉回来自覆盖映射诱导的同调同态乘 $\ell$ 的对偶，所以在 $\mathbb F_\ell$ 中为零；上同调转移是同调转移的对偶，在圆周一维为恒等，故也仍为恒等映射。覆盖变换为圆周旋转，所有一次类都不变，但非零的一次类不可能属于拉回的像。这正是缺少可用的 $1/\ell$ 时，不变量环同构不成立的情形。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** $A,C$ 都闭，且 $|A|=p$，故 $d(AV)=(-1)^p A\,dV=(-1)^p ABC$，而 $d(UC)=dU\cdot C=ABC$；乘上第二项的 $(-1)^{p+1}$ 即抵消。改为 $B+dT$ 后，先取
$$
U'=U+(-1)^p AT,\qquad V'=V+TC.
$$
由于 $A,C$ 闭，$dU'=AB+A\,dT$、$dV'=BC+dT\,C$，即所需的两个微分原像。新闭链与原闭链的差为 $ATC+(-1)^{p+1}(-1)^p ATC=0$。这一次不只在上同调上相等，采用上述微分原像时两个所得上闭链相等。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** $x^2=0$ 已是链上的等式。因此 $U,V$ 可以各取任意一次元素，而 $p=1$ 时新代表为 $xV+Ux$。一次空间的基为 $x,y,z$，所以所有结果恰是 $\operatorname{span}_{\mathbb R}\{[xy],[xz]\}$：例如取 $U=0,V=y$ 得 $[xy]\ne0$，取二者都零得 $0$。这与形式性相容，因为判据是三重积的**整个集合不包含零**时才排除形式性，不能仅据某次选择产生非零代表判定非形式性。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 一次空间中 $du=xy$ 非零，其余两个生成元为上闭链，故 $[x],[y]$ 是 $H^1$ 的基。二次有 $xy,xu,yu$ 三个基元，由外代数关系可知它们都闭，而边界只有 $xy$ 一维，故 $H^2$ 由 $[xu],[yu]$ 张成。对 $\langle[x],[y],[x]\rangle$ 取 $U=u,V=-u$，因为 $yx=-xy$，故 $M=-xu+ux=-2xu$。不定性子空间仍为零（一阶类乘积皆零），所以整个积是 $\{-2[xu]\}$。相比之下，$\langle[x],[x],[y]\rangle$ 等于 $\{[xu]\}$。两者都非零，但交换输入会改变结果，该运算不同于普通的交换乘法。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 在 $\Lambda(x)$ 中没有二次元素，故三重积是 $\{0\}$。在 $\Lambda(x,y)$ 中，取 $U=0,V=y$ 可得 $xy\ne0$，而任意两个一次微分原像选择的结果都只可能是 $xy$ 的倍数。因此目标三重积是 $\mathbb R[xy]$，严格包含来源的像。

一般地，映射将源中的定义数据诱导为目标中的定义数据，由此得到一个共同的陪集起点。如果在次数 $q+r-1$ 与 $p+q-1$ 的上同调映射都满射，目标的两个不定性乘积项分别是来源对应项的全像。于是共享起点之外的不定性子空间亦为对应的全像，便得到等号。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 选取中间类的上闭代表 $B=0$（处于其规定次数）。这使 $AB=BC=0$ 在链上已经成立，可取 $U=V=0$，从而产生结果 $0$。因此三重积总有定义，而定理 21.1 给出以零为起点的陪集，正是 $I(a,c)$。若不定性空间非零，其他微分原像的选择可能产生非零值；不过该集合仍包含零，所以不能由此给出非形式性的障碍。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 复合运算的参数公式已在正文给出，令复合为单位元立即得
$$
T_{m,n,k}^{-1}=T_{-m,-n,-k+mn}.
$$
令 $A=T_{1,0,0},B=T_{0,1,0}$。则 $AB=T_{1,1,1}$，$BA=T_{1,1,0}$，且竖直平移居于中心，因此 $ABA^{-1}B^{-1}=(AB)(BA)^{-1}=T_{0,0,1}$。拉回 $\eta$ 时，$x\,dy$ 变成 $(x+m)dy$，而 $dz$ 变成 $dz+m\,dy$；相减仍为 $x\,dy-dz$，所以该形式可下降至商流形。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 由命题 22.2，任意闭一形式的类由 $[\alpha],[\beta]$ 线性生成。所以所给形式与 $a\alpha+b\beta$ 的差为恰当形式，在任何闭纤维上的积分为零；而 $\alpha,\beta$ 限制于竖直纤维为零，故原周期为零。也可以将正向纤维在普遍覆盖上看成至 $T_{0,0,1}$ 的路径；前题已证该基本群元素为交换子，故其一次同调类为零，闭一形式沿该纤维的积分为零。

沿固定 $x,y$ 的正 $z$ 纤维，$\eta=-\mathrm dz$，沿正向纤维一周的积分为 $-1$。上述闭形式的结论不适用于它，因为 $\eta$ 并不闭，$d\eta=\alpha\wedge\beta$，故对它积分不只由闭路的同调类决定。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 具有重复因子的两个楔积为零。另两项有
$$
\alpha\wedge\beta\wedge\eta=-\mathrm dx\wedge\mathrm dy\wedge\mathrm dz,\qquad
\beta\wedge\alpha\wedge\eta=\mathrm dx\wedge\mathrm dy\wedge\mathrm dz.
$$
按取向约定，基本立方体体积形式积分为 $1$，因此配对矩阵为
$$
\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
它非退化，同时分别核对了 $\alpha\wedge\eta$、$\beta\wedge\eta$ 的上同调非零，且两类线性无关。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 对一般 $\nu$，整数变换的复合仍封闭，第三参数的额外项为 $\nu m n'$，自由性与恰当不连续性的验证与原例相同。改用 $\eta_\nu=\nu x\,dy-dz$ 后，通过相同计算知其仍可下降至商流形，而 $d\eta_\nu=\nu\alpha\wedge\beta$。沿竖直圆平均的证明不变；连接同态为杯乘 $[\nu\,dx\wedge dy]$ 的同态。当 $\nu\ne0$ 时，基面零次到二次的该同态在实系数下仍为同构，所以 $H^1$ 与 $H^2$ 的基仍分别为 $\alpha,\beta$ 和 $\alpha\wedge\eta_\nu,\beta\wedge\eta_\nu$。任意两个一次类的乘积均为零，且 $\alpha\wedge\beta$ 以 $\eta_\nu/\nu$ 为原像；于是 $\langle[\alpha],[\alpha],[\beta]\rangle=\{[\alpha\wedge\eta_\nu/\nu]\}\ne\{0\}$，其集合的唯一元素非零，所以不形式。

若 $\nu=0$，所有识别是坐标独立的整数平移，所得是 $\mathbb T^3$。依次沿三个坐标圆作平均不改变上同调，且平均的像是常系数形式；它们构成微分为零的外代数子复形，由包含即可看出形式性。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** $u\wedge u=0$，而 $u\wedge v=(ae-bc)\alpha\wedge\beta=(ae-bc)d\eta$。故可取 $U=0,V=(ae-bc)\eta$，给
$$
\langle[u],[u],[v]\rangle=\{(ae-bc)[u\wedge\eta]\}.
$$
它确为单元素：任意两个一次上同调类的乘积为零，不定性子空间为零。若行列式 $ae-bc=0$，结果包含且只包含零。若行列式非零，则 $(a,b)\ne(0,0)$，因 $[\alpha\wedge\eta]$、$[\beta\wedge\eta]$ 是二次基，$[u\wedge\eta]$ 非零，故结果不含零。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 反转用于比较的环境定向，不改变变换保持或反转定向的性质，因此 $\chi$ 不变。保持 $s$ 自身定向时，$o_s\wedge o_{D(s)}$ 必须随环境定向反转，故每个 $D(s)$ 都变号；$\varepsilon_p$ 只依赖次数，因而在固定的系数坐标中，相应同构 $\varepsilon_p\Phi_p$ 在每次也变号。另一方面，把 $\mathbb Z^\chi$ 识别为局部定向群时，整数 $1$ 的对应生成元由所取的覆盖定向决定，它现在也变号。这样链的定向与系数的生成元均反向，顶次基本类仍给每点相同的局部生成元张量，故并未改变几何上带定向系数的基本类。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 记标准基为 $e_1,e_2$。一次胞腔边界是 $T-I$，送 $(x,y)$ 到 $(2y,0)$，因此 $H_1=\mathbb Z e_1$，$H_0=\mathbb Z[e_2]\oplus(\mathbb Z/2)[e_1]$。对一次边 $a$ 的提升，$\partial a=v\cdot t-v$，而对零次上链必须使用 $\varphi(v\cdot t)=T^{-1}\varphi(v)$。所以 $\delta$ 由 $T^{-1}-I$ 给出，送 $(x,y)$ 到 $(-2y,0)$，从而 $H^0=\mathbb Z e_1$，$H^1=\mathbb Z[e_2]\oplus(\mathbb Z/2)[e_1]$。圆周可定向，$\chi=1$，这就核对了互补次数的对偶。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 记 $\tau$ 为对径变换，则 $\tau^{-1}=\tau$，所以上链采用逆元的作用约定在这里不改变矩阵。上边界 $\delta^p$ 由原来的 $\partial_{p+1}$ 给出。普通系数下，$\delta^p$ 在 $p$ 奇时乘 $2$，在 $p$ 偶时为零。因此 $H^0=\mathbb Z$，全部正偶数次直到 $2r$ 都是 $\mathbb Z/2$，奇数次为零。符号系数下，$\delta^p$ 在 $p$ 偶且 $p<2r$ 时乘 $2$，在 $p$ 奇时为零，因此奇数次 $1,3,\ldots,2r-1$ 为 $\mathbb Z/2$，顶次 $H^{2r}=\mathbb Z$，其余都为零。

定向系数是符号系数。常系数上同调的零次 $\mathbb Z$ 在符号同调的顶次出现，普通上同调的所有正偶数次 $\mathbb Z/2$ 对应符号同调从零到 $2r-2$ 的各偶次；把系数再扭一次后，符号系数上同调的顶次 $\mathbb Z$ 对应普通零次同调，奇数次对普通奇数次。两个配对都符合 (23.4)，且高于 $2r$ 的各群为零。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 先允许 $a$ 的作用为任意自同构 $A$，令 $b$ 平凡作用。一维胞腔边界给出 $\partial_1(u,v)=(A-I)u$。沿方形四段的系数贡献依次是 $(m,0),(0,Am),(-m,0),(0,m)$：经过 $a$ 以后为 $Am$，走完反向 $a$ 后恢复 $m$，反向段以其终点的 $m$ 作为正向边坐标再乘反向定向的符号。因此 $\partial_2(m)=(0,(A+I)m)$。这给出
$$
H_2=\ker(A+I),\qquad H_1=\ker(A-I)\oplus\operatorname{coker}(A+I),
\qquad H_0=\operatorname{coker}(A-I).
$$
取 $A=T$，$T-I$ 送 $e_2$ 到 $e_1$，而 $T+I$ 的两个列向量是 $2e_1$ 和 $e_1+2e_2$。后者行列式为 $4$，商中由第二关系消去 $e_1$ 得到唯一关系 $4e_2=0$。因此 $H_2=0,\ H_1=\mathbb Z\oplus\mathbb Z/4,\ H_0=\mathbb Z$。扭曲时用 $A=-T$，两个矩阵 $A+I,A-I$ 分别变为 $-(T-I),-(T+I)$，故 $H_2=\mathbb Z,\ H_1=\mathbb Z,\ H_0=\mathbb Z/4$。再由 (23.4) 得未扭曲系数的 $H^0,H^1,H^2$ 依次为 $\mathbb Z,\mathbb Z,\mathbb Z/4$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 使用连通空间零次的定义：零上闭链沿任一路径传输不变，所以在一个基点取值后，其值恰需被所有回路固定，即 $H^0(X;N)=N^G$。零同调中，每条路径的边界把一个点的系数与另一端传输后的系数辨认；先用路径将各点的系数输运至基点，再对闭路作用关系取商，便得 $H_0(X;N)=N_G=N/\langle gn-n\rangle$。用 (23.4) 给 $H^0(X;M^\chi)$ 与 $H_n(X;M)$ 作对应（两次定向扭曲恢复原系数），再给 $H^n(X;M)$ 与 $H_0(X;M^\chi)$ 作对应即可。

不可定向时有元素作用为 $-1$，其余作用也是 $\pm1$；因此对平凡整数模的扭曲，不变量为零，余不变量为 $\mathbb Z/2$，即 $H_n=0,H^n=\mathbb Z/2$。对平凡 $\mathbb Z/4$ 的扭曲，不变量是 $\{0,2\}$，余不变量是 $\mathbb Z/4$ 模去同一二阶子群，两顶次群都为 $\mathbb Z/2$。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 自由生成元上的 $1/7$ 可提升到有理字符，因此不影响 Bockstein 像。另两项的阶分别是 $4$ 和 $3$；使整个限制字符为零必须同时消灭两项，所以最小正整数是 $12$。由定理 24.1 证明中的识别，$a$ 的阶为 $12$。在指定帽积类上的值等于 $3/4+2/3=17/12$，故
$$
\lambda_X(a,b)=(-1)^{(p-1)q}\frac{5}{12}\pmod{\mathbb Z}.
$$
这里的符号来自将 Bockstein 原像与 $b$ 交换至帽积求值所用的次序，不是自配对时的对称性符号。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 当 $p=q$ 为奇数时，(24.3) 给 $\lambda_X(a,a)=-\lambda_X(a,a)$，所以两倍为零。如果 $a$ 的阶为奇数 $d$，双线性还给 $d\lambda_X(a,a)=0$。因为 $2$ 与 $d$ 互素，该值为零。若整个非零挠群为奇数阶循环群，取生成元 $a$，则它与任意元素 $ka$ 的配对都是 $k\lambda_X(a,a)=0$。这使 $a$ 属于配对的根基，与完美性矛盾。仅由奇次交换符号不能断言偶阶挠元的自配对全为零，因为 $\mathbb Q/\mathbb Z$ 有非零的二阶元。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 以 $g=\overline{e_1}$，第一列给 $\overline{e_2}=-2g$，第二列给 $g+2\overline{e_2}=-3g=0$。商群的阶为行列式的绝对值 $3$，所以 $g$ 确为三阶生成元，且 $\overline{e_2}=g$。逆矩阵为
$$
Q^{-1}=\frac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$
故 $\lambda_X(g,g)=-2/3=1/3$ 模整数，$\lambda_X(\overline{e_2},g)=1/3$，两值相同，与 $\overline{e_2}=g$ 一致。任意两个类写成 $ug,vg$ 后，值为 $uv/3$ 模整数。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 已知 $\lambda_X(x,x)=-1/8$，所以 $\lambda_X(2x,3x)=-6/8=1/4$ 模整数。元素 $kx$ 与 $\langle 2x\rangle$ 正交当且仅当与生成元 $2x$ 正交，即 $-2k/8$ 为整数，故正交补为 $\langle 4x\rangle$。此正交补包含于 $\langle 2x\rangle$ 内，因此限制配对的根基正是这个二阶子群，不是完美配对。全群上的完美配对限制于子群后未必完美。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 加一维块 $(1)$ 后，其商群贡献 $\mathbb Z/\mathbb Z=0$，而负逆矩阵多出的那一项对两整数坐标的乘积总是整数，所以原配对不变。一般情况下，更换代表元所引入的 $Qw$ 项仅改变整数：例如左变量多出 $Qw$ 的贡献是 $-w^{\mathsf T}Q^{\mathsf T}Q^{-1}v=-w^{\mathsf T}v$。因此公式确在商上定义。若 $u$ 和每个类的值都为零，可令 $v$ 分别取各标准基元，得 $u^{\mathsf T}Q^{-1}$ 的每个坐标都是整数。因 $Q$ 对称，这等价于 $Q^{-1}u$ 是整数列，于是 $u\in Q\mathbb Z^d$，其类为零。有限商和其字符群有相同阶，故非退化也给出完美性；这个论证只用整数矩阵，而不假设存在相应流形。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 在模四胞腔上链中，零次到一次的微分为零，一次到二次为乘二。因此一次胞腔上闭链仅能取值 $0$ 或 $2$，二者约化到模二都给零，不能提升 $\mathbb{RP}^2$ 的非零一次类。为计算连接，从一阶胞腔取整提升一，其上边界是二；除以二得到二阶胞腔生成元。在整系数上同调中，该类为 $H^2(\mathbb{RP}^2;\mathbb Z)=\mathbb Z/2$ 的生成元；再约化到模二，为相应的模二二次生成元。因此两种 Bockstein 在本例均非零，但系数群不同。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 两个圆因子的一次生成元均有整系数闭提升，所以各自的模二拉回也有整数闭提升；因此 $\beta_2(a)=\beta_2(b)=0$，加法性给 $\beta_2(a+b)=0$。整系数闭提升的杯积为上闭链，也提升 $ab$，或者直接用（25.3）得 $\beta_2(ab)=0$。用杯平方独立检查时，$a^2=b^2=0$ 因为它们来自各圆周，而 $(a+b)^2=a^2+2ab+b^2=0$，与一次类的 Bockstein 公式一致。$ab$ 是二次类，不能调用一维平方公式，不过三次上同调群为零，因此亦有 $\beta_2(ab)=0$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 环按两因子截断为 $\mathbb F_2[x,y]/(x^4,y^3)$，故
$$
\beta_2(xy)=x^2y+xy^2,\qquad
\beta_2^2(xy)=x^2y^2+x^2y^2=0 .
$$
第一步的两项都还在各自顶次内；第二步使用 $\beta_2(x^2)=\beta_2(y^2)=0$，其余两项相同，在模二系数下相消，并非因超过维数而零。又 $\beta_2(x^3y)=x^4y+x^3y^2=x^3y^2$，其中 $x^4y$ 因第一个因子只有三维而零，最后一项为乘积空间非零的模二顶次类。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 设 $x\in\widetilde H^1(\mathbb{RP}^2;\mathbb F_2)$ 为生成元。在 $\mathbb{RP}^2$ 上有 $\beta_2 x=x^2\ne0$。约化悬挂可用 $S^1$ 与原空间的楔积实现；悬挂同构等价于与圆周的一次生成元作约化交叉积。该圆周类有整闭提升，故由（25.3）及两个投影拉回的自然性可得相应的交叉积公式。模二连接在圆周因子上的作用为零，只剩另一因子的项，得到 $\beta_2(\sigma x)=\sigma(x^2)\ne0$。也可由悬挂相对长正合列和系数长正合列的自然比较得同一关系，可能的交换符号在模二消失。楔空间 $S^2\vee S^3$ 的二次生成元从 $S^2$ 拉回，而 $H^3(S^2;\mathbb F_2)=0$，自然性给它的 $\beta_2=0$，故不可能有同伦等价。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 第 $k+1$ 胞腔的整系数边界是第 $k$ 胞腔的 $m$ 倍；转置后，次数 $k$ 到 $k+1$ 的整上边界也是乘 $m$。因 $m$ 为偶数，模二微分为零，所以这两次各有一个模二生成元。提升第 $k$ 个生成元为一，上边界除以二后取模二，得 $\beta_2(x)=(m/2\bmod2)y$。$m=2$ 时非零，$m=4$ 时为零，但仅看原来的模二胞腔链复形，两个都是零微分下的两个一维项，因此不能区分。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 对 $x^3$，三个可能非零的正次运算值为 $\operatorname{Sq}^1=x^4$、$\operatorname{Sq}^2=x^5$、$\operatorname{Sq}^3=x^6$，因为三个系数 $3,3,1$ 都奇；更高指标的运算值因不稳定性为零。对 $x^4$，$i=1,2,3$ 的系数分别为 $4,6,4$，模二都零，而且 $i=3$ 的输出次数七也已超过顶维。$i=4$ 的系数是一，相应的最高平方是 $x^8$，因超过顶维而为零。$i>4$ 又由不稳定性为零。故 $x^4$ 的所有正次结果都为零，但原因不尽相同。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 对 $u^2$，将 $u+u^2$ 平方，模二交叉项相消，得到 $u^2+u^4$；所以升二次的 $\operatorname{Sq}^2(u^2)=0$，而升四次的 $\operatorname{Sq}^4(u^2)=u^4\ne0$。对 $u^3$，展开 $(u+u^2)^3=u^3+u^4+u^5+u^6$（中间二项系数三模二为一），在 $\mathbb{CP}^4$ 中高于 $u^4$ 的幂均为零，故总平方是 $u^3+u^4$。此时唯一非零的正次部分是 $\operatorname{Sq}^2(u^3)=u^4$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** Cartan 的三项为 $\operatorname{Sq}^2(x^2)u$、$\operatorname{Sq}^1(x^2)\operatorname{Sq}^1(u)$ 和 $x^2\operatorname{Sq}^2(u)$。第一项为 $x^4u$，中项因两个因子的 $\operatorname{Sq}^1$ 都为零而消失，第三项为 $x^2u^2$。故 $\operatorname{Sq}^2(x^2u)=x^4u+x^2u^2$。两项都是六次类，却分别处在 Künneth 分解的双次数 $(4,2)$ 和 $(2,4)$，均未超过相应因子的截断次数，因而线性无关，不能互相抵消。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 记球面在正次上同调中的生成元为 $z$。如果 $f^*z$ 非零，它就等于唯一的非零低次上同调类 $\sigma^s u$。由自然性，
$$
0=f^*(\operatorname{Sq}^2z)=\operatorname{Sq}^2(f^*z)=\sigma^s(u^2).
$$
左边为零是因球面没有高两次的上同调，右边非零是由悬挂同构，矛盾。若 $\Sigma^s\mathbb{CP}^1\cong S^{2+s}$ 的包含有一个回缩映射，设包含为 $i$、回缩为 $r$，就有 $i^*r^*=\operatorname{id}$，要求 $r^*z$ 非零。这与上述任何映射在该次的拉回为零冲突。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 悬挂前，$\mathbb{CP}^2$ 的二次类 $u$ 有非零的 $u^2$，而楔和中二次来自 $S^2$，其平方从球面已为零。悬挂后，两个空间的正次数都只有三、五，三次平方应在六次，所以普通杯积都为零。原先四次的 $u^2$ 悬挂为五次，并不是 $\sigma u$ 的新杯平方；该类可由稳定运算公式 $\operatorname{Sq}^2(\sigma u)=\sigma(u^2)$ 得到。楔和上的三次生成元从 $S^3$ 拉回，故该运算为零。于是两空间虽然普通环相同，稳定 Steenrod 平方仍可区分它们。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**练习 27.1 题解。** 用 (27.2)，$H(b\circ f\circ a)=2^2\cdot(-3)\cdot H(f)=-12$。预合成诱导从 $X_{f\circ a}$ 到 $X_f$ 的比较映射，顶次有向生成元的拉回乘 $-3$，故负号在这里产生。后合成的比较映射在顶胞腔为恒等，在底球面的生成元拉回乘 $2$；底次类参与杯平方，故相应因子为四。即使将 $b$ 换成度 $-2$，平方后的符号也不会抵消 $a$ 的负号。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**练习 27.2 题解。** 用 $a,b$ 表示球面乘积两因子的生成元。两个单因子的平方均为零，故 $(a+b)^2=ab+ba=(1+(-1)^n)ab$。由于顶次上同调的拉回将生成元映为 $ab$，对 $n=3$ 得到 $H=0$，对 $n=4$ 得到 $H=2$。$n=3$ 的零来自三次类交叉项因分次交换符号相消；事实上该维数任意这样的平方在整顶次群中都为零。该 Hopf 不变量为零本身不足以判定附着映射是否零伦。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**练习 27.3 题解。** 若原类为 $[f]$，则 $[f]+3[\iota_n,\iota_n]$ 的不变量为 $-5+3\cdot2=1$，由加法公式及偶维 Whitehead 平方的计算得到。改目标球定向只会将底次生成元变成负，平方不改；等价地，后合成度负一给因子 $(-1)^2=1$。即使反转源球定向使不变量变成 $5$，也不能仅更换定向将绝对值从五变到一。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**练习 27.4 题解。** 胞腔只在 $0,4,8$ 次，故中次群为 $\mathbb Z$ 且流形单连通（没有一胞腔），从而可定向。Poincaré 对偶将 $H^4$ 与 $H_4$ 同构，整系数上同调和同调在这里都无挠；于是中次杯积配对与对基本类求值给出 $\mathbb Z$ 上的完美配对。秩一自由阿贝尔群上的整数完美配对的矩阵只能是 $(1)$ 或 $(-1)$。所以 $\mathbb H P^2$ 的四次生成元平方非零；楔和里的四次生成元从 $S^4$ 拉回，而该球没有八次上同调，平方为零。尽管分次群同构，上同调环不同构，也不可能同伦等价。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**练习 27.5 题解。** 取 $S^n$ 的生成元 $x$；由两个因子上的度和 Künneth 同构知 $F^*x=r a+s b$。由于 $x^2=0$，自然性给
$$
0=F^*(x^2)=(r a+s b)^2=2rs\,ab
$$
（$n$ 偶）。而 $ab$ 生成一个无挠整数群，所以 $rs=0$。楔和折叠在两个因子上都是恒等，要求 $r=s=1$，不满足这个条件，故没有这样的延伸。该论证不只是说附着盘上的某个坐标公式行不通，而是排除了任意连续延伸。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**练习 28.1 题解。** $a=2,b=4$，$t=0,1$ 两项的系数分别为 $\binom32=3$ 与 $\binom20=1$，都模二非零，故
$$
\mathrm{Sq}^2\mathrm{Sq}^4=\mathrm{Sq}^6+\mathrm{Sq}^5\mathrm{Sq}^1.
$$
$X_f$ 的正次数只有 $6,12$。第一个复合的首个运算将六次类映入十次上同调，另一个复合先映入七次上同调，这两群均为零，因此 $\mathrm{Sq}^6\bar x_f=0$。由 (28.1) 可知 $H(f)$ 为偶数。该结论未推出它必为零，Whitehead 平方在该偶维就给出二。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**练习 28.2 题解。** $12=4\cdot3$，故取 $a=4,b=8$。在 $t=0,1,2$ 时，组合数分别为 $\binom74=35$、$\binom62=15$、$\binom50=1$，都为奇数。因此
$$
\mathrm{Sq}^{12}
=\mathrm{Sq}^4\mathrm{Sq}^8+\mathrm{Sq}^{11}\mathrm{Sq}^1
+\mathrm{Sq}^{10}\mathrm{Sq}^2 .
$$
作用于十二次类时，右侧的第一步分别到二十次、十三次、十四次；而映射锥的正次上同调仅在十二和二十四，故这些中间次数的上同调群均为零。于是整 Hopf 不变量能被二整除。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**练习 28.3 题解。** 若 $a+b=16$ 且 $a,b>0$，则 $b-1=15-a$，在四个低位恰是 $a$ 的逐位取补。由 $\mathbb F_2$ 中的二进制乘积分解，要让 $\binom{b-1}{a}$ 为奇数，$a$ 的每个非零位都须同时是 $b-1$ 的非零位。$a$ 非零而两者逐位不交，故不可能；因此该结论亦适用于满足 Adem 关系条件的全部拆分。该展开不能分离出系数为一的 $\mathrm{Sq}^{16}$，因而不能据此推出映射的存在性。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**练习 28.4 题解。** 两个锥在整系数和模二系数上都只有四、八两个正次生成元。整杯平方分别为 $0$ 与 $2y$，故整上同调环区分它们；模二后两者均平方零，上同调环同构。对四次生成元，正次平方只有 $\mathrm{Sq}^4$ 可能落到非零群，但它就是模二杯平方，两者都零。对八次生成元，一切正次平方超出顶次；对零次的单位，一切正次平方按不稳定性也是零。因此全部这些模二平方在两者间一致，而整数杯积仍能区分有效附着和零附着。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**练习 28.5 题解。** 由最高平方，$\mathrm{Sq}^6(u^3)=(u^3)^2=u^6\ne0$。另一方面，$\mathrm{Sq}^1(u^3)=0$（目标为奇数次），而第 26 章的射影公式给
$$
\mathrm{Sq}^4(u^3)=\binom32 u^5=u^5,\qquad
\mathrm{Sq}^2(u^5)=\binom51u^6=u^6 .
$$
因此 $n=6$ 的 Adem 关系两侧同为 $u^6$。在这里 $u^3$ 的次数为六，但 $H^{10}(\mathbb{CP}^6;\mathbb F_2)$ 并不为零，含有第一个运算的非零值 $u^5$；因此不满足定理 28.1 所用的映射锥中间次数上同调消失条件。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**练习 29.1 解答。** 这里 $d=4,m=2$，令 $x$ 次数 4、$y$ 次数 11，取 $\mathbb Q[x]\otimes\Lambda(y)$，$dx=0$、$dy=x^3$。选取四次上同调生成元的闭代表，三次幂在十二次上同调为零，故存在一个十一次多项式形式作为微分原像，由此构造拟同构。代数上该微分将 $y\mathbb Q[x]$ 单射送到 $x^3\mathbb Q[x]$，故只有 $1,x,x^2$ 的上同调类。两个不可分解生成元分别在 4、11 次，所以这两次有理同伦一维，其余 $k\ge2$ 次为零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**练习 29.2 解答。** $S^4$ 的模型取 $|x|=4,|y|=7$，$dx=0$、$dy=x^2$。由于 $dx=0$，Leibniz 公式给 $d(yx)=x^3$，所以上同调类为零；但 $x$ 是自由偶次多项式生成元，其三次方作为代数元素仍非零。七次上同调为零，因为该次代数的唯一基元 $y$ 的微分不为零；七次有理同伦则由极小模型的不可分解生成元 $y$ 确定，维数为一。因此同一次数的上同调群与有理同伦群可以具有不同维数。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**练习 29.3 解答。** 两边的加法上同调都在 $0,2,4,6$ 各一维，其余为零。$\mathbf{CP}^3$ 的模型为次数 $2,7$ 的 $x,y$，$dy=x^4$，所以有理同伦仅在 2、7 次一维。$S^2\times S^4$ 的模型由两球面张量：第一个给 2、3 次，第二个给 4、7 次，四个次数各一维。乘法也能区分：射影空间的非零二次类平方是非零四次类；乘积中任一二次类来自 $S^2$，它的平方为零。因此分次加法群同构并不足以确定上同调环。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**练习 29.4 解答。** 两个奇球面的极小模型各为一个外生成元，乘积模型为 $(\Lambda(u,v),0)$，其中 $|u|=3$、$|v|=5$。顶次上同调由非零的乘积 $uv$ 生成，次数 8；但 $uv$ 是可分解的，在不可分解商中为零，所以不对应八次有理同伦生成元。非零有理同伦只有 3、5 次各一维。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**练习 29.5 解答。** 普通上同调环为 $\mathbb Q[u]/(u^2)$，正次不可分解商只剩二次类 $u$。若如此计算，将遗漏 $\pi_3(S^2)\otimes\mathbb Q\cong\mathbb Q$。这个环不是一个自由的分次交换代数：唯一的非零正次不可分解元素是偶次的，而自由偶次生成元的平方不可能被代数关系直接设为零。极小模型必须保留自由生成元的平方 $x^2$，再以三次生成元 $y$ 的微分 $dy=x^2$ 令它成为边界。模型与截断环拟同构可证明形式性，但不可分解商须取极小模型的不可分解元素空间。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**练习 30.1 解答。** 将两个 $S^2$ 模型张量，得到 $x_1,x_2$ 两个二次偶生成元和 $y_{11},y_{22}$ 两个三次奇生成元，微分为 $dy_{11}=x_1^2,dy_{22}=x_2^2$，没有四次生成元。二、三、四次有理同伦维数因此为 $2,2,0$；楔和的对应维数是 $2,3,2$。乘积模型中 $x_1x_2$ 闭但不是边界，代表非零的顶次上同调类；楔和模型另有 $y_{12}$ 使该杯积类成为边界，然后还需两个 $z_i$ 使五次的两个上同调类成为边界。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**练习 30.2 解答。** 取三个二次生成元为 $x_1,x_2,x_3$。为使所有二次生成元的乘积成为边界，添 $y_{ij}$（$i\le j$）六个，微分给六项不同的 $x_i x_j$，所以至四次都无额外上同调。五次项为 $x_k y_{ij}$，共 $3\cdot6=18$ 项。其微分是 $x_kx_ix_j$；每个总指数为三的单项式都可选出任一出现的 $x_k$，剩下的是另一对因子，故像张成三变量三次单项式的空间，维数为 $\binom{5}{3}=10$。核为八维，且从四次到五次的微分为零，因此须添加八个四次生成元。按第 30.2 节继续使更高次数的上同调类成为边界而不改低次，就得到所求维数 $(3,6,8)$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**练习 30.3 解答。** 前三个生成元在二、三、四次给出所需上同调：$x,z$ 分别给两个正次类，$x^2$ 为边界，而 $y$ 本身不闭。在五次，只有 $xz,xy$ 两项，$d(xz)=0$、$d(xy)=x^3\ne0$，并且四次没有送入五次的边界。所以要添一个四次生成元 $w$ 令 $dw=xz$。这不会引入新的四次上同调类，因 $xz$ 的旧类非零；也不增加五次代数元素。目标楔和的上同调在四次以上为零，故后续可按同样的逐层延拓完成，不改这些生成元。二、三、四次有理同伦维数分别是 $1,2,1$；三次的两个生成元为 $y,z$，不是只有闭生成元 $z$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**练习 30.4 解答。** 第一回缩将 $[\iota_1,\iota_1]$ 送到 $S^2$ 的恒等类的 Whitehead 平方，将另一条平方和混合积送到零；第二个回缩的作用交换两个自平方。由[第二十七章](27_integer_hopf_invariant_and_whitehead_square.md)，二球面的 Whitehead 平方的 Hopf 不变量绝对值为 2，故有理化非零，张成球面的三次有理方向。于是任何三条积的线性关系经回缩都迫使两条平方的系数为零。剩下的混合积由第 30.3 节的杯积论证为无限阶元素，所以其系数也为零。三维有理向量空间中的三个线性无关向量构成一组有理基。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**练习 30.5 解答。** 六次有四个三阶纯多项式单项式，三项 $y_{11}y_{12},y_{11}y_{22},y_{12}y_{22}$，以及四项 $x_i z_j$。前四个基元均为上闭链，但已经是五次微分的像。其余七个基元的微分均在由 $x_1\rho_1,x_2\rho_1,x_1\rho_2,x_2\rho_2$ 张成的空间内：对三个 $y$ 乘积，Leibniz 逐个给
$$
d(y_{11}y_{12})=-x_1\rho_1,\quad
d(y_{11}y_{22})=-x_2\rho_1-x_1\rho_2,\quad
d(y_{12}y_{22})=-x_2\rho_2.
$$
四个 $x_i z_j$ 的像恰是上述四个闭元素；它们独立，因为前两项的 $y_{11}$ 系数分别含 $x_1x_2,x_2^2$，后两项的 $y_{22}$ 系数分别含 $-x_1^2,-x_1x_2$。故其余七项上的微分秩为 4，核为 3。一组周期代表是
$$
y_{11}y_{12}+x_1z_1,\qquad
y_{11}y_{22}+x_2z_1+x_1z_2,\qquad
y_{12}y_{22}+x_2z_2 .
$$
它们各自带不同的 $y$ 乘积，来自五次代数元素的六次上边界仅为纯多项式，故确实为三个线性无关的上同调类。下一步须添加三个五次生成元使其成为上边界；没有现有五次生成元，且后续不改较低次数。因此 $\dim_{\mathbb Q}\pi_5(X)_{\mathbb Q}=3$。

</div>

## 第三十一章

[返回章末习题](31_thom_class_euler_class_and_integral_gysin_sequence.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 任取一个非零常向量，得到一个处处非零的截面，所以 $e=0$。记 $v$ 为从 $S^{r-1}$ 拉回的定向生成元。由对基点的自然性，$q_!v$ 限制到任一基点均为 $1$，所以 $q_!v=1\in H^0(B;R)$。相应短正合列是
$$
0\to H^k(B;R)\xrightarrow{q^*}H^k(B\times S^{r-1};R)
\xrightarrow{q_!}H^{k-r+1}(B;R)\to0.
$$
映射 $b\mapsto q^*b\smile v$ 是右分裂，因为 $q_!(q^*b\smile v)=b$。而 $v^2$ 是球面上超维的杯积拉回，故为零。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 每条纤维的正生成元改为它的负元，由唯一性 $U$ 改成 $-U$，故 $\Phi$ 也改成 $-\Phi$，$e=s^*j(U)$ 改成 $-e$。球面和圆盘对未改变，连接同态 $\delta$ 不变，而 $\Phi^{-1}$ 改成 $-\Phi^{-1}$，所以 $q_!$ 改成 $-q_!$。$q^*$ 保持原样；任何同态乘以 $-1$ 都不改像和核，因此序列各处的正合性不受影响。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 底空间环有 $a^2=b^2=0$，而 $ab$ 生成四次。Euler 乘法在零次把 $1$ 送到 $a+b$，是单射；在二次把 $u a+v b$ 送到 $(u+v)ab$，是满射，核由 $a-b$ 生成。故总空间零次为 $\mathbb Z$，一次为零，二次为 $\mathbb Z\langle q^*a\rangle$（模去 $a+b$ 所生成的子群），三次经 $q_!$ 同构到 $\mathbb Z\langle a-b\rangle$，四次为零，五次经 $q_!$ 同构到 $\mathbb Z\langle ab\rangle$，其余为零。取 $c\in H^3(S(E);\mathbb Z)$ 满足 $q_!c=a-b$，则
$$
q_!(q^*a\smile c)=a(a-b)=-ab.
$$
故 $q^*a\smile c$ 是五次生成元。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** $v$ 的次数为 $r-1$，在这个次数 $q_!v=\Phi^{-1}\delta(v)=1$。对一次底类应用余边界杯积公式，得到
$$
\Phi^{-1}\delta(q^*u\smile v)=-u\smile\Phi^{-1}\delta(v)=-u.
$$
总输入次数为 $r$，校正因子为 $(-1)^{r-r+1}=-1$，所以 $q_!(q^*u\smile v)=u$，正是左投影公式。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 若 $k<r-1$，Gysin 序列中位于 $q^*$ 两侧的底空间上同调次数 $k-r$、$k-r+1$ 均负，故它是同构。在 $k=r-1$，$q_!$ 的像为 $H^0(B;\mathbb Z)=\mathbb Z$ 中乘 $e$ 的核。由 $q_!$ 的自然性，这个整数恰是总空间类限制到各定向纤维的系数；反过来像中的每个整数确实由总空间某类得到。若 $e$ 的阶为 $N$，核为 $N\mathbb Z$；若无限阶则核为零，限制映射的像仅含零类。

</div>

## 第三十二章

[返回章末习题](32_lens_spaces_cohomology_and_bockstein_multiplication.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解。** 这里 $m=2$、$N=5$。偶次 $2,4$ 分别由 $a,a^2$ 生成 $\mathbb Z/5$，零次与五次为 $\mathbb Z$，一次、三次及更高次为零。底空间的 $x^2$ 在四次生成 $\mathbb Z$，经 Gysin 序列的余核映为模五生成元，故 $a^2=q^*(x^2)\ne0$。$a^3$ 位于六次而为零，也可由 $x^3=0$ 看出。取五次生成元 $w$，全部关系为 $5a=0$、$a^3=0$、$aw=0$、$w^2=0$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解。** 两者在零到三次各有一维。对于 $N=6$，循环生成元无论映至模四的 $1$ 或 $3$，其六倍均是 $2\bmod4$，不存在提升。故一次生成元 $\eta$ 的平方是二次生成元，环为 $\mathbb F_2[\eta]/(\eta^4)$。对于 $N=12$，将循环生成元送到 $1\bmod4$ 可以提升，故 $\eta^2=0$，环为 $\mathbb F_2[\bar a,\eta]/(\bar a^2,\eta^2)$。两者的 $\bar a\eta$ 都是顶次生成元，但唯一非零一次类的平方不同，因而不是同构的分次环。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解。** $\mu_2=\{1,-1\}$ 在实坐标上是对径作用，故 $L_2^{2m+1}$ 就是 $\mathbb{RP}^{2m+1}$。因 $2\equiv2\bmod4$，有 $\bar a=\eta^2$，把它代入 $\bar a^{m+1}=0$ 得 $\eta^{2m+2}=0$，从而环是 $\mathbb F_2[\eta]/(\eta^{2m+2})$。最高非零幂 $\eta^{2m+1}=\bar a^m\eta$，由 Gysin 的奇次同构确为生成元。截断指数等于流形维数加一。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解。** 每个 $\mu_M$ 轨道分成 $[\mu_M:\mu_N]=M/N$ 个 $\mu_N$ 轨道。有限群自由作用给局部互不重叠的提升；复坐标乘单位标量保实定向，两个商的定向可从同一个球面降下，因此每个局部逆像分支均保向。记覆盖为 $f$，两边的射影投影满足 $q_M f=q_N$，所以 $f^*(a_M)=q_N^*x=a_N$。覆盖映射的局部度均为 $+1$，故 $f_*[L_N]=(M/N)[L_M]$。若 $w_M,w_N$ 均在相应定向基本类上取值 $1$，配对给 $f^*w_M=(M/N)w_N$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解。** 若 $\ell\nmid N$，在 $\mathbb F_\ell$ 中乘 $N$ 可逆，由 Gysin 序列可知中间次数均为零，仅零次、顶次为 $\mathbb F_\ell$；乘法就是奇维球面的环，顶类平方为零。若 $\ell\mid N$，Euler 类为零，各偶次类为 $\bar a^i$，其中 $\bar a$ 是二次拉回类；取 $q_!\eta=1$，各奇次类为 $\bar a^i\eta$，范围皆为 $0\le i\le m$。分次交换律给 $2\eta^2=0$，而 $2$ 可逆，故 $\eta^2=0$。所以环为
$$
\mathbb F_\ell[\bar a]/(\bar a^{m+1})\otimes_{\mathbb F_\ell}\Lambda_{\mathbb F_\ell}(\eta).
$$
列举的两族基元证明没有其他关系。模二时这条分次交换律不强制平方为零，因而需进一步检验模四提升。

</div>



## 第三十三章

[返回章末习题](33_alexander_whitney_and_simplicial_shuffle_maps.md#习题)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 写 $P_{ij}=(i,j)$。正三角形的边界为 $[P_{10},P_{11}]-[P_{00},P_{11}]+[P_{00},P_{10}]$，负三角形的边界为 $-[P_{01},P_{11}]+[P_{00},P_{11}]-[P_{00},P_{01}]$。相加后两条对角边的贡献相消；两条竖边之差是 $S((x[1]-x[0])\otimes y)$，先取右边而后左边。两条横边是 $-S(x\otimes(y[1]-y[0]))$，先负顶边再正底边。故与张量边界的公式完全一致。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 三条洗牌路径为 $\mathrm{HHV},\mathrm{HVH},\mathrm{VHH}$，逆序数分别为 $0,1,2$，符号是 $+,-,+$。顶点序依次为
$$
\begin{aligned}
&(0,0),(1,0),(2,0),(2,1),\\
&(0,0),(1,0),(1,1),(2,1),\\
&(0,0),(0,1),(1,1),(2,1).
\end{aligned}
$$
第一条以第二个位置为切点，前段取第一因子的三个顶点，后段取第二因子的两个顶点，保留原张量。对其余切点，横步出现在后段或纵步出现在前段，就产生一个退化因子。对第二及第三条，至少有一个纵步先于某个横步，不可能在一个切点两侧分别只留下横步、只留下纵步，故没有非零的张量项。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 正三角形的两个投影是 $(s_1x,s_0y)$，负三角形的是 $(s_0x,s_1y)$。在切点零和二分别相减，留下
$$
x[0]\otimes(s_0y-s_1y)+(s_1x-s_0x)\otimes y[1].
$$
切点一除正项 $x\otimes y$ 外，还有负项 $-s_0(x[0])\otimes s_0(y[1])$，来自先纵后横的洗牌路径。在未正规化的链复形中，这些张量不必为零。对退化项取商后，每个额外张量至少有一个退化因子，故余项全部为零，仅余 $x\otimes y$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 对 $(x,y,z)$ 的次数 $n$，先以 $z$ 为右因子并以 $j$ 为切点，再在前段取 $x$，切点为 $i$，可得
$$
\sum_{0\le i\le j\le n}x[0,\ldots,i]\otimes y[i,\ldots,j]\otimes z[j,\ldots,n].
$$
若先从左侧分出 $x$，再将后段分为 $y$ 与 $z$，仍由同一对切点 $i,j$ 确定，得到相同表达式。由于没有交换张量因子，故无附加符号。将 $x=y=z$ 后，这就是三重对角的链切取。依次对三个上链求值，只有它们所规定的分段维数保留；两种加括号的方式给出相同表达式，故杯积结合，不需要先取上同调。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 一个 $n$ 单纯形对可写成 $(x,v_n)$，其中 $v_n$ 是顶点 $v$ 在次数 $n$ 的常值单纯形。若 $x$ 退化为某个 $s_i$ 的像，则 $v_n$ 也是该 $s_i$ 的像，所以这对退化；反之，整对退化必使 $x$ 退化。边界从不改变标号 $v$，故正规链为 $\bigoplus_{v\in D_0}N(X)$。与之相符，$N(D)$ 只在零次有自由模 $R[D_0]$。式 (33.1) 只能保留 $p=n$ 的项 $x\otimes v$；(33.2) 只能有全为横步的洗牌路径，将其映回 $(x,v_n)$。所以本例两边复合均严格为恒等。

</div>

## 第三十四章

[返回章末习题](34_eilenberg_zilber_homotopy_and_graded_commutativity.md#习题)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 写 $o=(0,0),u=(0,1),v=(1,1)$。对 $o$，$c(o)=[o,o]=0$，而 $o-\iota\epsilon(o)=0$；对 $v$，$\partial c(v)=v-o$，等于右端。对 $[u,v]$，有
$$
\partial c[u,v]=[u,v]-[o,v]+[o,u],\qquad
c\partial[u,v]=[o,v]-[o,u],
$$
两式相加得到原边。若保持最小元的保序映射把首点也送到最小元，那么在目标先加最小元会得到重复；在定义域先加入最小元再逐点映射同样得到这一对重复。若原链自身在目标合并其它相邻点，两边仍同为退化。因此正规化不会破坏公式的相容性。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 用例 34.3 的普遍填充值 $-[(0,0),(0,1),(1,1)]$。表示纵边时，第一坐标恒为 $0$，目标三顶点为 $(0,0),(0,1),(0,1)$，所以是退化项。表示所给横边时，第二坐标恒为 $1$，目标三顶点为 $(0,1),(0,1),(1,1)$，也退化。故两条边的 $H_1$ 都为零。一般的退化对同时经由 $\sigma_i$ 缩小两个标准因子，所以它的表示映射携带一个保持最小元的格点满射。该满射在正规化中将 $u_n$ 映为零；由已构造的低次自然性也将 $z_n$ 映为零，再与 $c$ 交换即可将 $cz_n$ 映为零。故收缩所构造的映射在正规化链复形上良定义。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 给三因子的坐标步标上 $1,2,3$。若先洗牌前两组，再把其结果与第三组洗牌，则一个最终步词唯一分解成两步：删掉全部 $3$ 得前两个因子的步词；将 $1,2$ 合并为一组，则读出与 $3$ 的洗牌。若先做后两组也有同样的唯一分解。因此两种结合顺序枚举相同的路径集合。第一次洗牌的符号由组内逆序数决定，第二次洗牌的符号由该组与外组之间的逆序数决定；总数就是大编号步先于小编号步的对数，不依赖分组。因此映射结合，且符号完全一致。

只交换两个因子时，第一组有 $p$ 步、第二组有 $q$ 步；每一对跨组步在交换标号前后恰有一次计为逆序，因此新旧逆序数相加为 $pq$，符号之比为 $(-1)^{pq}$。总次数 $p+q$ 并非两组步数的配对数，因而不能确定该符号。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 商 $K$ 有一个非退化顶点 $v$ 和一个非退化边 $e$；边的两个面都等于 $v$，故正规边界为零。更高单纯形皆退化：标准一单纯集中的高维单纯形是保序映射到 $[1]$，像若为单点，则经 $[0]$ 分解；否则该映射为到 $[1]$ 的满射。对维数大于一的源，两种满射分解的降维部分都可写成退化映射的复合。取商映射是单纯映射，故退化像在商中仍退化。于是张量复形在度 $0,1,2$ 各为 $\mathbb Z,\mathbb Z^2,\mathbb Z$，微分全零；其它度为零。由定理 34.2 这些就是 $K\times K$ 的同调群。

顶次生成循环可取 $S(e\otimes e)$，即横纵洗牌的二单纯形减纵横洗牌的二单纯形。它是循环且不可能为边界，因为 $A$ 送它到非零的 $e\otimes e$，而目标张量边界为零。对换因子把两个洗牌项互换，因此使生成元乘 $-1$；这符合 $(-1)^{1\cdot1}$ 的情形。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 令 $f$ 在双次数 $(1,1)$ 按 $a\otimes b$ 取值，记
$$
\lambda=fA\kappa_*H\Delta_* .
$$
这是一次上链，因为 $H$ 升一次而 $f$ 在总次数二上求值。式 (34.5) 与 $\kappa\Delta=\Delta$ 给
$$
a\smile b+b\smile a
=fA\kappa_*H\Delta_*\partial
=\delta\lambda ,
$$
其中另一项由 $f\partial=0$ 消失，$\delta\lambda=\lambda\partial$。特征二时 $-1=1$，分次交换的符号不再区分奇偶；但等式仅说明两个杯积的差为余边界，并不蕴含对应上链相等。比如在标准二单纯形上取模二闭一次上链 $a,b$，在三条边 $01,12,02$ 上分别取 $(1,0,1)$ 和 $(0,1,1)$；各自在三角形的边界上求值为零。按前后段杯积，$a\smile b$ 在三角形上取 $1$，$b\smile a$ 却取 $0$。这说明上链与其所代表的上同调类需要区分。

</div>


## 第三十五章

[返回章末习题](35_simplicial_cocycle_models_and_cohomology_representability.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解。** 一个 $2$-单纯形由三个边值 $(c_{01},c_{02},c_{12})$ 确定，且
$$
c_{12}-c_{02}+c_{01}=0.
$$
因此 $c_{02}=c_{01}+c_{12}$。面 $d_0$ 删除顶点零，取值 $c_{12}$；$d_1$ 取 $c_{02}$；$d_2$ 取 $c_{01}$。边如果由一个顶点退化而来，它的上链值由 $\Delta^0$ 拉回，正规化一次链中没有对应基元，所以值为零。三条非退化边的值仅需满足满二单纯形上的余循环关系。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解。** 缺面 $d_1\Delta^2$ 是边 $02$。设其值为 $c$，满面上的余循环条件为 $b-c+a=0$，故 $c=a+b$。这得到一个上链延拓并保证其在满面上余边界为零，因而是余循环。唯一性是因为未知值的系数 $-1$ 可逆，而不是因为任意次数的角填充都唯一。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解。** $S^2$ 的正规化链只有一个基顶点与一个二次生成元，微分为零。故 $H^1(S^2;A)=0$、$H^2(S^2;A)=A$；若固定基点，一、二次的答案不变。由 (35.4)，两类映射的同伦类分别为零群与 $A$。给定 $a$，在唯一非退化二单纯形取上链值 $a$，在退化单纯形照规定取零；没有非退化三单纯形，故它是余循环。将该余循环限制到每个标准单纯形，按 (35.2) 就得到代表 $a$ 的映射。两个不同的 $a$ 之差不可能是余边界，因为没有非退化一次单纯形。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解。** 绝对正规化上链在次数零是 $A^2$、次数一是 $A$，而 $\delta(b_0,b_1)=b_1-b_0$，为满射，故 $H^1(\Delta^1;A)=0$。相对端点时次数零的上链为零，次数一仍是 $A$，所以 $H^1(\Delta^1,\partial\Delta^1;A)=A$。边值 $a$ 是绝对上链 $(0,a)$ 的余边界，可以用柱体证明给出到零的同伦。若固定两端，就只能取两端都为零的零次上链，不能产生非零 $a$。故同一映射的相对同伦类非零。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解。** 洗牌先沿第一方向再沿第二方向，得到正号单纯形 $[00,10,11]$；先沿第二方向再沿第一方向，得到负号单纯形 $[00,01,11]$。$P$ 额外乘 $(-1)^1$，因此
$$
P([0,1])=-[00,10,11]+[00,01,11].
$$
取交错边界得到 $[01,11]-[00,10]+[00,01]-[10,11]$，两个对角边项相消。另一方面 $P(\partial[0,1])=[10,11]-[00,01]$，因为次数零的棱柱就是相应顶点的竖边。两式相加正是上边 $[01,11]$ 减下边 $[00,10]$，验证端点次序及符号。

</div>

## 第三十六章

[返回章末习题](36_cochain_fibrations_and_explicit_coboundary_torsors.md#习题)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解。** 次数一的全上链模型由两个顶点的赋值 $(b_0,b_1)$ 确定，取余边界给唯一非退化边的值 $b_1-b_0$。核是 $b_0=b_1$ 的对角线，等于该次数的 $K(A,0)$。给定边值 $a$，所有提升都是 $(t,t+a)$，其中 $t\in A$ 任取；同时给两坐标加上同一元素，定义提升集合上的自由传递作用。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解。** $X$ 的唯一顶点上有三个提升，标作 $0,1,2$。若边的起点提升值是 $t$，余边界条件要求终点为 $t+1$，故在基底唯一的非退化边上方的三条边依次是 $0\to1,\ 1\to2,\ 2\to0$。一个单纯截面必须给基底顶点选一个提升 $t$，再给那条边选起终点同为 $t$ 的提升，但上述三条边中不存在这样的边。等价的上链论证如下：只有一个顶点，任一零次上链在那条自环上的余边界为零，不可能等于 $1$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解。** 在标准 $\Delta^2$ 上，可令 $b_{01}=b_{02}=0,b_{12}=a$，其余边界为 $b_{12}-b_{02}+b_{01}=a$。但在 $X$ 中这三条边在商中均变为退化边，任一正规化一次上链在这三边必须取零。因此不存在从该局部提升下降的全局上链，且不存在其他全局一次上链能产生非零 $z$。这一结论不与各标准单纯形上存在局部提升矛盾；局部提升未必与全部边界识别相容。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解。** 记两种平移为 $T_\eta,T_{\eta'}$。在目标挠子上，$T_{\eta'}T_\eta^{-1}$ 对每个提升加上 $\eta'-\eta$ 的相应拉回。它是余循环，因为两次余边界相同。若两侧都有截面，目标的截面同伦类是一个自由传递的 $H^n(X;A)$-挠子，因此两种同构在这些类上的作用相同，恰当 $[\eta'-\eta]=0$，即其差是余边界。若差是非零余边界，两个映射仍未必在各单纯形上相等，只是对同伦类的平移相同。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解。** 边界只有一次基元，所以给定的边值自动满足边界上的方程。相对正规化链只有一个满二单纯形基元，故 $H^2(X,Y;A)\cong A$，且没有次数一的相对上链能改动该值。任取上链延拓，它在三边的值仍是给定的边值，因此障碍值是
$$
a-(b_{12}-b_{02}+b_{01}).
$$
若为零，这三个值已确定一个定义于全 $\Delta^2$ 上的一次上链，且满足满单纯形上的方程；若非零，就不存在可用于修正的相对一次上链，故不能填充。

</div>


## 第三十七章

[返回第三十七章](37_two_stage_postnikov_models_and_loop_transport.md)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 若 $k=0$，拉回在每个单纯形上就是选一个底单纯形和一个 $m$ 次余循环，限制与退化都逐分量进行，故 $T_0=K(A,n)\times K(B,m)$。于是 $[X,T_0]\cong H^n(X;A)\times H^m(X;B)$。从 (37.4) 看，任何 $f$ 均有提升 $b=0$，每一条回路的 $F^*k$ 又都为零，故 $D_{f,0}=0$。第二个坐标直接由所选提升 $b$ 的上同调类给出，而 $b=0$ 提供不需额外选择的起点。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 令 $z=F^*k$。对棱柱恒等式应用上闭链 $z$，得 $\delta(zP)=f_1^*k-f_0^*k$。两个提升上链 $b,\widetilde b$ 的差 $c$ 为余循环，且在起端为零。于是对 $c$ 用同一恒等式，末端限制为 $\delta(cP)$，是余边界。两个提升的末端因此在相同底映射 $f_1$ 上同伦，虽然在链层不必完全相同。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** $2\le n<m$，所以 $H^n(S^m;A)=0$，底映射都同伦到零。零底映射的任一回路认同两端后给 $\overline F:S^m\times S^1\to K$。由于 $H^n(S^m\times S^1;A)=0$，该图同样零伦；故 $\overline F^*k=\delta\mu$ 可在柱体两端识别后的空间上取余边界的原像。将 $\mu$ 拉回柱体，其两端相同；棱柱恒等式给 $(F^*k)P=-\delta(\mu_{\rm cyl}P)$，传递为零。零底映射有提升 $b=0$，所以以它为起点，(37.4) 把 $[S^m,T_k]$ 识别为 $H^m(S^m;B)\cong B$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 若 $|c|=q$，张量微分给
$$
 \partial Q(c)=\mathrm{sh}(\partial c\otimes[0,1,2])
   +(-1)^q\mathrm{sh}\bigl(c\otimes([1,2]-[0,2]+[0,1])\bigr).
$$
第一项是 $Q(\partial c)$，其余三个正是 $P_{12}-P_{02}+P_{01}$；中间缺面带负号是因为删去顶点 $1$。令 $L=G^*k$，则 $L\partial Q=0$，所以 $L(P_{12}-P_{02}+P_{01})=-\delta(LQ)$。取上同调后，第 $02$ 边的传递等于第 $01$ 与 $12$ 边的传递之和。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 在每个单纯形 $\sigma:\Delta^r\to K$ 上，将提升 $b$ 换成 $b+\sigma^*\eta$；其余边界由 $\sigma^*k$ 变成 $\sigma^*(k+\delta\eta)$。拉回限制与此加法交换，逆映射由减去 $\sigma^*\eta$ 给出，因而得到在底空间上方的单纯同构。沿一个回路，换 $k$ 只给 (37.2) 多出 $(\delta F^*\eta)P$，由棱柱恒等式为
$$
 \iota_1^*F^*\eta-\iota_0^*F^*\eta-\delta((F^*\eta)P)
   =-\delta((F^*\eta)P).
$$
首尾同为 $f$，前两项相消，故两种传递类相同。

</div>

## 第三十八章

[返回第三十八章](38_cup_square_postnikov_lifts_and_secondary_labels.md)

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** $H^2(S^2\vee S^3;\mathbb Z)\cong\mathbb Z$，而 $H^4=0$，所以每个整系数底上同调类都可提升。$H^1=0$，故任何回路的圆方向一次分量都是零，因此 (38.2) 中的传递子群为零。每个底类上的纤维是 $H^3\cong\mathbb Z$ 的挠子；选一个提升以后得到整数标签，但该挠子没有独立于原点选择的零元。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** $p=0$ 时位移子群为零，纤维可用整数标记。$p=3$ 时位移子群为 $6\mathbb Z$，例如 $0,6$ 对固定底映射代表两个不同提升类，但沿对应圆生成元的底映射回路传递后，两者在总空间中同伦（反转回路方向取相反位移）。$p=-3$ 位移子群仍为 $6\mathbb Z$，同样六类；只是同一方向的回路传递变号，不会改变最终的等价关系。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 四次上同调为零，所有 $a$ 均可提升。取 $\xi=b_1e_1+b_2e_2+b_3e_3$，则按一次类的反交换律，
$$
 a\smile\xi=(p b_3-q b_2+r b_1)e_1e_2e_3.
$$
整数线性组合形成 $\gcd(p,q,r)\mathbb Z$，各系数全为零时取最大公因数为零。因此纤维是 $\mathbb Z/(2\gcd(p,q,r))\mathbb Z$ 的挠子，约定模零为 $\mathbb Z$。故传递子群由三个系数的最大公因数确定。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 记 $h$ 为 $H^2(\mathbb{CP}^2;\mathbb Z)$ 的超平面生成元，$h^2$ 生成四次上同调。因此 $(ph)^2=p^2h^2$ 仅在 $p=0$ 时为零，其余底类没有提升。对 $a=0$，第三次上同调为零，所以唯一的非空纤维仅有一个类。这里由障碍排除非零底类，而非由同一底类内的回路识别得到。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 余循环表示、圆的正规化链复形的两项分解与棱柱传递都适用于 $\mathbb F_2$ 系数。仍写 $z=a\times1+\xi\times\sigma$；其平方的交叉项现在是 $2(a\smile\xi)\times\sigma=0$，而 $\sigma^2=0$，故圆方向分量为零，所有回路的传递为零。对 $X=S^2\times S^2$，两生成元 $\alpha,\beta$ 各自平方为零，且交叉项系数二消失，所以四个底类均满足障碍条件。$H^3(X;\mathbb F_2)=0$，故每个底类各有唯一提升类。

</div>

## 第三十九章　映射环面的相对同调与 Wang 正合列

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

球面仅 $H_0,H_2$ 非零，各为 $\mathbb Z$。在零次差映射是零，在二次则是乘 $-4$，于是 $H_0(T_f)=H_1(T_f)=\mathbb Z$，$H_2(T_f)=\mathbb Z/4\mathbb Z$，$H_3(T_f)=0$，更高次也为零。二次没有来自 $H_1(S^2)$ 的项，故 $j_*$ 就是从 $\mathbb Z$ 到这个商的自然投影；基本类的像具有阶四。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

整系数下，反射在一次同调上诱导乘以负一的同态，$D_1=-2$，故 $H_1=\mathbb Z\oplus\mathbb Z/2\mathbb Z$，$H_2=\ker(-2)=0$。用 $\mathbb F_2$ 时，$-2$ 变成零，一次纤维同调群既为余核，也为核，因此 $H_1=\mathbb F_2^2,\ H_2=\mathbb F_2$。两种系数下 $H_0$ 都是系数环本身，因为空间连通；三次以上为零。变化的是一次差映射，而非零次。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

记三个圆的基本类为 $a_1,a_2,a_3$。差映射的像由 $a_2-a_1,a_3-a_2,a_1-a_3$ 生成，余核为由任一圆类的像生成的无限循环群；核恰为 $\mathbb Z(a_1+a_2+a_3)$。由（39.1），$\delta$ 将 $H_2(T_f)$ 同构到该对角整数子群。$H_1(T_f)\cong\mathbb Z^2$，两个生成元分别来自纤维类的共同像及固定楔点截面。零次为 $\mathbb Z$，三次以上为零。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

零次差映射给关系 $b-a,c-b,a-c,a-d,0$，故余核由 $\{a,b,c,d\}$ 的共同类及 $e$ 类自由生成。对核中的元素，$d$ 的系数必须为零，因为没有顶点送到 $d$；然后 $a,b,c$ 的系数必须相等，而 $e$ 的系数任意。于是 $H_0(T_f)\cong H_1(T_f)\cong\mathbb Z^2$，一次同调群由 $a+b+c$ 与 $e$ 经过连接同态识别。各点的参数柱给出一条有向边：前三条构成一个圆，$d$ 附着一条悬挂边，$e$ 单独构成另一个圆，从而也得到两个连通分支，每个分支含一个独立循环。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

$p$ 次循环仍由 $z,x^\uparrow$ 生成，来自 $w,y^\uparrow$ 的关系变为 $mz=0$、$kz-mx^\uparrow=0$。关系矩阵的元素最大公因数为 $g=\gcd(m,k)$，行列式绝对值为 $m^2$，所以 $H_p(T_f)\cong\mathbb Z/g\mathbb Z\oplus\mathbb Z/(m^2/g)\mathbb Z$。短列的两端仍各为 $\mathbb Z/m\mathbb Z$。若 $m\mid k$，第二个关系等价于 $mx^\uparrow=0$，$x^\uparrow$ 可选作商群生成元的提升并给分裂。若 $m\nmid k$，不变因子 $m^2/g>m$，中间群有阶超过 $m$ 的元素，不可能是两端的直和。

</div>

## 第四十章　环面束的整同调与底圆循环覆盖

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

差矩阵的两列为 $(-1,1)$ 和 $(-1,-1)$，所以 $e_2=e_1$ 且 $2e_1=0$。其行列式为二，故该类确有阶二，整核为零。又 $\det A=1$，所以（40.3）在零到三次分别给 $\mathbb Z,\ \mathbb Z\oplus\mathbb Z/2\mathbb Z,\ \mathbb Z,\ \mathbb Z$，以上皆零。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

差矩阵在 $e_1$ 上为零、在 $e_2$ 上为 $-2$，余核为 $\mathbb Z\oplus\mathbb Z/2\mathbb Z$，核为 $\mathbb Z e_1$。又 $\det A-1=-2$，故 $H_0=\mathbb Z,\ H_1=\mathbb Z^2\oplus\mathbb Z/2\mathbb Z,\ H_2=\mathbb Z\oplus\mathbb Z/2\mathbb Z,\ H_3=0$，更高为零。环面内的平移保持定向，沿底圆绕行一周的粘合映射反转定向；所以总空间基本群的定向特征等于底圆绕行次数模二。对应的连通二重覆盖正是拉回底圆的二重覆盖。它的粘合矩阵 $A^2$ 是恒等，故覆盖空间是三环面。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

$A-\mathrm{id}$ 的像是 $3\mathbb Z e_1$，而 $A^2-\mathrm{id}$ 的像是 $6\mathbb Z e_1$。原空间的一次同调群由 $e_1$（三阶）、$e_2,t_A$（自由）直和，覆盖空间的一次同调群由 $e_1$（六阶）、$e_2,t_{A^2}$（自由）直和。覆盖诱导同态将两条纤维坐标送到同名类，且 $t_{A^2}\mapsto2t_A$。传递用 $\mathrm{id}+A$，故 $e_1\mapsto2e_1$、$e_2\mapsto3e_1+2e_2$，并 $t_A\mapsto t_{A^2}$。自由坐标在覆盖诱导同态下没有核；六阶循环因子模三所得映射的核是由 $3e_1$ 生成的二阶群。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

直接相乘得 $A^3=\left(\begin{smallmatrix}13&8\\8&5\end{smallmatrix}\right)$，所以差矩阵是 $\left(\begin{smallmatrix}12&8\\8&4\end{smallmatrix}\right)$。行列式是 $-16$，矩阵元素最大公因数是四，两个不变因子均为四。于是 $H_1=\mathbb Z\oplus(\mathbb Z/4\mathbb Z)^2$。纤维挠子群含十六个元素，但每个元素的阶整除四，不能是十六阶循环群。差矩阵满秩，$\det A^3=1$，故 $H_2=\mathbb Z$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

两者迹都是六，行列式都是一。$A-\mathrm{id}=\left(\begin{smallmatrix}4&2\\2&0\end{smallmatrix}\right)$、$B-\mathrm{id}=\left(\begin{smallmatrix}5&-1\\1&-1\end{smallmatrix}\right)$，行列式均为 $-4$，特别是两者都没有一次纤维不变方向。由（40.3）两者零至三次的有理 Betti 数都是 $(1,1,1,1)$。但前一个差矩阵的元素最大公因数为二，挠子群是 $(\mathbb Z/2\mathbb Z)^2$；后一个最大公因数为一，挠子群是 $\mathbb Z/4\mathbb Z$。这两群不同构，因为仅有后一个包含四阶元素。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 设 $x(\theta)=(\cos\theta,\sin\theta)$，定义连续实函数 $h(\theta)=f(x(\theta))-f(x(\theta+\pi))$。因为 $x(\theta+2\pi)=x(\theta)$，有 $h(\theta+\pi)=-h(\theta)$。若 $h(0)=0$ 已得到所求；否则 $h(0),h(\pi)$ 异号，由介值定理，某 $0<\theta<\pi$ 有 $h(\theta)=0$。这就是 $f$ 在一对对径点处相等的结论。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 假设奇映射存在，下降为 $\bar g:\mathbb{RP}^2\to\mathbb{RP}^1$。沿一条从 $x$ 到 $-x$ 的球面路径提升，目标端点同样翻转，因此 $\bar g^*u_1=u_2$，其中两者都是对应射影空间的非零一次类。然而 $u_1^2=0$，由杯积自然性必有
$$
 u_2^2=(\bar g^*u_1)^2=\bar g^*(u_1^2)=0.
$$
在 $\mathbb{RP}^2$ 中该平方是非零二次类，矛盾。矛盾来自两个射影空间一次生成元的杯平方性质，而非一次群本身。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 任一连续映射 $f:S^n\to\mathbb R^n$ 都有某个对径点对 $x,-x$ 函数值相同。球面上 $x\ne -x$，故此映射不单射。另一方面将 $S^n$ 当作 $\mathbb R^{n+1}$ 的单位球面，包含映射 $x\mapsto x$ 就是连续单射。后一映射目标空间的维数是 $n+1$ 而不是 $n$，该映射的所有对径点具有不同函数值，说明定理的维数条件不可省。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 定义向量值函数 $f(x)=(a(x),b(x),0)\in\mathbb R^3$。对 $S^3$ 到 $\mathbb R^3$ 应用 Borsuk–Ulam 定理，得某个 $x$ 使 $f(x)=f(-x)$，其对应坐标相等，即同时有 $a(x)=a(-x)$ 与 $b(x)=b(-x)$。若只分别考察一个实函数，至多保证其对径差有某个零点；两个函数各自的零点可能位于不同位置。对上述向量值映射应用定理，才能保证两个对径差函数具有共同零点。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 将这些向量记为 $v_1,\ldots,v_{n+2}$。集合 $C_i$ 由有限个闭条件 $x\cdot(v_i-v_j)\ge0$ 给出，故在球面上闭；有限个内积必有最大值，所以构成覆盖。若同一 $C_i$ 包含 $x,-x$，则 $x\cdot v_i$ 同时是所有 $x\cdot v_j$ 的最大值和最小值，故这些内积均等于某个 $c$。又 $\sum_jv_j=0$，所以 $(n+2)c=0$、$c=0$。前 $n+1$ 个 $v_j$ 是标准基，于是 $x$ 的所有坐标都为零，与条件 $x\in S^n$ 矛盾。所以没有一个集合含这样一对点。由此多一个集合的覆盖可知推论 41.4 的集合数上界是尖锐的。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 写总质量为 $M>0$、分布函数为 $G(t)=\mu((-\infty,t])$。由于没有原子，任一 $t$ 的左、右极限均等于 $G(t)$，因此 $G$ 连续。有限性还给 $G(t)\to0$ 当 $t\to-\infty$，以及 $G(t)\to M$ 当 $t\to+\infty$，故对某个有限 $t_0$ 有 $G(t_0)=M/2$。单点的质量为零，于是 $\mu((-\infty,t_0))=\mu((t_0,\infty))=M/2$。这里只需要分布函数的极限性质，无须测度具有紧支撑。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 一条经过圆心的直线，由绕圆心的旋转半周将两开半圆盘互换，均匀面积相同，而直线本身面积零。反过来若一条直线不经圆心，先取平行且过圆心的直线；将其移到原直线位置时，在移动方向的一侧，质量减少两直线之间的正面积部分（若移出圆盘，该侧质量直接降到零）。因此过圆心是均匀圆盘被严格平分的必要且充分条件。对两个不同圆心，唯一经过二者的直线就是连接它们的直线，恰为共同严格平分线。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 取竖直直线 $x_1=0$。对每组点，它的左、右开半平面和直线上各有一个点。因此两组都满足严格两侧点数至多 $\lfloor3/2\rfloor=1$，是共同弱平分线。若直线不经过任何一点，对任一组而言左右两侧的点数都是整数且和恰为三，不可能相等；故甚至单独一组也无法满足该条件。边界上的点不计入任一开半空间。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 在 $\mathbb R^d$ 选 $d+1$ 个仿射无关的球心 $0,e_1,\ldots,e_d$，分别取任意正半径的球内均匀体积测度。对于任一均匀球，过球心的超平面由中心对称确实平分；不经过球心则与平行的过球心超平面之间有严格正体积的球段，若超平面在球外，则一侧体积为零。因此任一严格二分超平面必须经过该球心。

若公用平面为 $\{x:u\cdot x=t\}$，经过 $0$ 给 $t=0$，再经过每个 $e_j$ 给 $u_j=0$，所以 $u=0$，不是超平面。矛盾；该组测度不存在共同严格二分。这说明测度个数的上界 $d$ 一般不能增大。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 设原子测度为 $\delta_p$。若超平面不经过 $p$，便有一侧质量一、另一侧质量零；若经过 $p$，两个开半空间的质量都为零。不可能都是 $1/2$。这不满足定理 42.1 所需的所有超平面质量为零的条件。不过任选经过 $p$ 的超平面，两个严格开半空间内的点数都是零，均不超过 $\lfloor1/2\rfloor=0$，因此满足定理 42.2 的离散弱平分。两条定理的假设和结论不同，因而并不矛盾。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 有限树可逐次将悬挂边形变回缩至其连接顶点，直到一点，故范畴数为一。若图含回路，取一棵生成树，至少有一条树外边。树外边加上树中连接它两端的唯一路径确定一个整系数一次胞腔循环；它非零，因为图没有二维胞腔，而该循环在这条边的系数是 $\pm1$。等价地，对这条边取值一、其余边取值零的胞腔一次上链，在这条循环上取值 $\pm1$，给出非零的 $H^1$ 类。故范畴数至少为二。有限一维复形的维数上界给出范畴数至多为二。若原图作为 CW 图允许环边或重边，则先对每条边插入两个彼此不同、也不属于其他边的内点。所得图具有同一拓扑实现，并为有限一维单纯复形；因此命题 43.3 的上界仍适用。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** $u^n\ne0$ 给出范畴数至少为 $n+1$，因为它有 $n$ 个正次因子，而不是 $2n$ 个。另一方面，$n+1$ 个复仿射开集 $z_i\ne0$ 覆盖 $\mathbb{CP}^n$，各仿射图可由比值 $z_j/z_i$ 与 $\mathbb C^n$ 识别，因此可缩。范畴数正好为 $n+1$。实维数上界为 $2n+1$，$n\ge1$ 时比仿射图覆盖给出的上界弱；$n=0$ 时空间是一点。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** 若至多二维的有限单纯复形 $Y$ 支配 $T^3$，则命题 43.1 和维数上界给 $4=\operatorname{cat}(T^3)\le\operatorname{cat}(Y)\le3$，矛盾。另一方面，令 $f:T^2\to T^3$ 为 $f(x,y)=(x,y,1)$，$g:T^3\to T^2$ 为 $g(x,y,z)=(x,y)$，则 $gf=\operatorname{id}_{T^2}$，所以 $T^2$ 确实由 $T^3$ 支配。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 每个因子的顶类拉回后，$m$ 项杯积是积空间的顶次生成元（由自由胞腔同调与各因子的外积得到），所以范畴数至少为 $m+1$。在第 $j$ 个球面选两两不同的 $p_{j,1},\ldots,p_{j,m+1}$。取第 $i$ 个开集为 $\prod_j(S^{n_j}\setminus\{p_{j,i}\})$，它是若干欧氏空间的积，本身可缩。给定元组 $(x_j)$，各坐标 $x_j$ 至多排除一个指标，$m$ 个坐标至多排除 $m$ 个索引，至少有一个开集包含该元组。故范畴数恰为 $m+1$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 在每个球面上分别选两个不同于楔点的点，第一个开集在两个球面上分别去掉所选第一个点，第二个开集分别去掉所选第二个点。由商拓扑的定义，这两个集合均开且构成覆盖：其在每个球面上的原像分别是删去一点的球面，两个球面中的楔点均被保留。用立体投影将每个删去一点的球面识别为欧氏空间，并平移坐标使楔点对应原点；径向收缩同伦始终固定楔点，故可粘合为各开集的收缩同伦。这里两个球因子的像在楔和中都是闭子空间，限制到所给开集仍为相对闭子空间；与参数区间作积仍闭。两段收缩在共同的楔点柱上都为常值，由有限闭覆盖的粘贴引理知所得同伦连续。将楔和回缩至其中一个球面的映射以相应包含映射为截面，故该球面的非零顶类拉回也非零，范畴数至少为二。楔和的范畴数因此为二，而上一题的两球面之积的范畴数为三。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**解 44.1。** 设 $H(x,0)=x,H(x,1)=gf(x)$。对 $Y\times Y$ 中的任一带规则 $s_i$ 的开集 $V_i$，取其在 $f\times f$ 下的原像。将局部路径规则分为三段：先用 $H(x,\cdot)$ 连接 $x$ 与 $gf(x)$，再用 $g(s_i(f(x),f(y),\cdot))$ 连接 $gf(x)$ 与 $gf(y)$，最后逆向使用 $H(y,\cdot)$ 连接至 $y$，各占三分之一参数。所有拼接点两侧的取值相等，所以规则连续，且不增加开集个数。这也说明同伦等价时两边的拓扑复杂度相等。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**解 44.2。** 由上述空间同胚，$\operatorname{cat}(\mathrm{SO}(3))=\operatorname{cat}(\mathbb{RP}^3)=4$，后一等式由模二三次杯幂及四个坐标开集得到。拓扑群结构用在命题 44.2：先构造相对旋转 $x^{-1}y$ 的路径，再将该路径左乘 $x$，得到 $\mathrm{TC}(\mathrm{SO}(3))=4$。只知道一般空间的范畴数，不能据此确定其拓扑复杂度。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**解 44.3。** 令 $v(z_1,z_2)=(iz_1,iz_2)$。它与原向量的实欧氏内积为零且长度为一，故是全局单位切向量场。第一段由 $x$ 和 $v(x)$ 张成的平面半圆从 $x$ 到 $-x$；第二段 $g(-x,y,t)$ 的分母在 $y=x$ 且 $t=1/2$ 时为零，而该开集排除了 $y=x$。排除的对角点对全部属于 $U_0$（单位球面上 $x\ne-x$），故两个开集仍覆盖积空间。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**解 44.4。** 偶数维情形下 $z^2=-2u_1u_2$，$u_1u_2$ 在整数、模二或奇素数系数下都是相应的顶次生成元。整数中 $-2$ 非零，模奇素数中也非零，均给出拓扑复杂度至少为三的下界；模二中这个特定平方为零，不能由该平方得到上述下界。某个系数环下杯积障碍消失，并不能推出存在两个局部规则；整数系数的下界仍排除此情形。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**解 44.5。** 记 $a_i,b_i$ 是由第 $i$ 个 $X$ 因子拉回的类。因为 $a_i^2=b_i^2=0$ 且全是偶次，有 $z_a^2=-2a_1a_2$、$z_b^2=-2b_1b_2$。将两式相乘并交换中间两个因子时符号为正，得到
$$
z_a^2z_b^2=4a_1b_1a_2b_2\ne0.
$$
这里 $a_1b_1a_2b_2$ 是四个二球面的积的整系数顶次生成元。四个因子 $z_a,z_a,z_b,z_b$ 在对角线上均为零，故 $\mathrm{TC}(S^2\times S^2)\ge5$。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**解 45.1。** 此处 $n-1=1$，所以每个 $q\ge0$ 的整系数同调均为 $\mathbb Z$。另由$\pi_1(\Omega S^2)=\pi_2(S^2)=\mathbb Z$，故连通圈空间的 $H_1$ 是该群的阿贝尔化，仍为 $\mathbb Z$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**解 45.2。** $n-1=2$，故 $q=0,2,4,6$ 对应 $H_q=H^q=\mathbb Z$，$q=1,3,5$ 对应零。普遍系数公式的扩张项为 $\operatorname{Ext}^1_{\mathbb Z}(H_{q-1},\mathbb Z)$，而所有同调群均是自由的，所以这些项均为零。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**解 45.3。** $d_4$ 的三个微分分别为 $(4,0)\to(0,3)$、$(4,3)\to(0,6)$、$(4,6)\to(0,9)$，每一个均为从一个 $\mathbb Z$ 到另一个 $\mathbb Z$ 的同构。所有相应的更高次项之间亦有移位同构，故终页仅有 $(0,0)$ 的 $\mathbb Z$；第三个微分的目标项亦属于谱序列，虽不在前三个源项的次数范围内。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**解 45.4。** 生成元的纤维次数依次为 $k(n-1)=4k$。由微分自然性，乘数依次是 $(-2)^k$，所以在给定的四个次数上分别为 $1,-2,4,-8$。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**解 45.5。** $S^1$ 不单连通，$\Omega S^1$ 也不连通，不能沿用本章由单连通底空间与连通纤维所得的推导。将每条回路提升为从 $0$ 出发的实路径，提升的终点是绕数 $j\in\mathbb Z$。在紧开（等价于一致收敛）拓扑下，该提升对应为同胚：投影映射由覆盖投影逐点复合，连续；给定一条基点回路，任何与它一致距离充分小的回路逐点相除，所得单位复数始终位于一个不含对径点的开弧上，具有取值于固定实开区间的连续辐角。选取在起点为零的辐角，经归一化后加到原回路的实提升上即为邻近回路的唯一实提升；连续辐角在包含该比值的紧子弧上连续，且当两回路一致距离趋零时该辐角一致趋零。因此实提升依赖于回路连续，且终点整数局部恒定。固定 $j$ 的路径空间是由从 $0$ 到 $j$ 的连续实路径构成的凸仿射空间，可利用线性插值收缩至直线 $t\mapsto jt$。故每个整数对应一个可缩分量，$H_0=\bigoplus_{j\in\mathbb Z}\mathbb Z$，高次同调都为零。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**解 46.1。** $n=3$ 时用普通二项式系数，得 $a_1^2=2a_2$、$a_2a_3=\binom52a_5=10a_5$、$a_1^5=5!a_5=120a_5$。仅用 $a_1$ 生成的子环在 $a_2$ 的次数上仅包含 $2\mathbb Z a_2$，因而不能生成 $a_2$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**解 46.2。** 此时 $m=1$，下标正是次数。两个奇下标元素相乘给 $a_1^2=0$（次数二）及 $a_3a_5=0$（次数八）。两个二次偶下标元素相乘给 $a_2^2=2a_4$（次数四）；而 $a_1a_4=a_5$（次数五），因为 (46.2) 的系数是 $\binom20=1$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**解 46.3。** 整系数关系为 $a_1^p=p!a_p$，模 $p$ 后系数消失，故 $\overline a_1^{\,p}=0$。另一方面，整系数同调自由，普遍系数公式给模 $p$ 的相应次数仍为一维 $\mathbb F_p$ 向量空间；整生成元的约化 $\overline a_p$ 正是它的生成元。仅由 $\overline a_1$ 生成的子代数在该次的分量为零，不能生成该类。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**解 46.4。** 奇维球面时，$a_1^k=k!a_k$，在 $\mathbb Q$ 中 $k!$ 可逆，故该环为次数 $n-1$ 的多项式环 $\mathbb Q[a_1]$。偶维球面时保持 $a_1^2=0$，用 $a_2^r=r!a_{2r}$ 生成所有偶下标元素，再乘 $a_1$ 生成奇下标元素，故是 $\Lambda_{\mathbb Q}(a_1)\otimes\mathbb Q[a_2]$，次数分别为 $n-1,2(n-1)$。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**解 46.5。** 在 $a_0$ 上乘数为一。设 $(\Omega f)^*a_{k-1}=d^{k-1}a_{k-1}$，由微分自然性得到
$$
d_n\bigl((\Omega f)^*a_k\bigr)
=f^*x\,(\Omega f)^*a_{k-1}
=d^k x a_{k-1}.
$$
$d_n$ 在相应纤维项与目标项之间是同构，故 $(\Omega f)^*a_k=d^k a_k$，归纳成立。若 $d=-1$，偶下标生成元保持符号，奇下标生成元取负。

</div>
