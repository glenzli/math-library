# 习题解答

## 第一章

<div data-mb-solution="homotopy-outer-circle-answer" data-mb-for="homotopy-outer-circle">

**解答 1.1**　取

$$
H(x,t)=\left(1-t+\frac{2t}{\|x\|}\right)x\qquad(x\in A,\ t\in I).
$$

$A$ 中没有零点，所以公式连续。比例系数为正，因而 $\|H(x,t)\|=(1-t)\|x\|+2t$。这是 $\|x\|$ 与 $2$ 的凸组合，位于 $[1,2]$。在 $t=0$ 时 $H$ 是恒等映射，在 $t=1$ 时为 $x\mapsto 2x/\|x\|$。若 $x\in S_2$，则比例系数恒为 $1$。所以末时刻的映射收缩到 $S_2$，且同伦全程固定 $S_2$。

</div>

<div data-mb-solution="homotopy-interval-endpoints-answer" data-mb-for="homotopy-interval-endpoints">

**解答 1.2**　若这样的 $r:I\to\{0,1\}$ 存在，将其后复合包含映射 $\{0,1\}\hookrightarrow\mathbb R$，得到实值连续函数 $h$，满足 $h(0)=0$、$h(1)=1$。由中间值定理，存在 $t\in I$ 使 $h(t)=1/2$，与 $h(I)\subseteq\{0,1\}$ 矛盾。

</div>

<div data-mb-solution="homotopy-identity-cylinder-answer" data-mb-for="homotopy-identity-cylinder">

**解答 1.3**　从 $(X\times I)\amalg X$ 到 $X\times I$，在第一支上取恒等映射，在第二支上取 $x\mapsto(x,0)$。两个公式对粘合的点取同一值，因而下降为连续映射 $M_{\operatorname{id}_X}\to X\times I$。反向映射取 $(x,s)\mapsto[x,s]$，由商映射在第一支上的限制给出。两映射的复合在每个代表上都是恒等，特别地 $j(x)=[x,0]$，所以 $j(X)$ 对应 $X\times\{0\}$。

</div>

<div data-mb-solution="homotopy-cone-two-points-answer" data-mb-for="homotopy-cone-two-points">

**解答 1.4**　在两条柱线上分别取公式

$$
(a,t)\longmapsto(\cos(\pi t),\sin(\pi t)),\qquad
(b,t)\longmapsto(\cos(\pi t),-\sin(\pi t)).
$$

将 $y$ 送到 $(1,0)$，将锥顶代表 $v$ 送到 $(-1,0)$。两条柱线的 $t=0$ 都送到 $y$ 的像，$t=1$ 都送到 $v$ 的像。故公式下降为连续映射 $C_f\to S^1$。两条柱线分别一一覆盖去掉端点的上下半圆，故下降后的映射双射。$C_f$ 是两个闭区间与两个单点的有限余并的商，因而紧。连续双射 $C_f\to S^1$ 把闭集送成 Hausdorff 空间中的紧集，因此是闭映射，逆映射连续。

</div>

[返回第一章练习](01_homotopy_and_deformation_retracts.md#练习)

## 第二章

<div data-mb-solution="fundamental-group-basepoint-paths-answer" data-mb-for="fundamental-group-basepoint-paths">

**解答 2.1**　令 $c=[\bar v*u]\in\pi_1(X,y)$，则 $c^{-1}=[\bar u*v]$。按照先走左边的乘法约定，对任意 $[\alpha]\in\pi_1(X,x)$，有

$$
c\,\Phi_u([\alpha])\,c^{-1}
=[\bar v*u*\bar u*\alpha*u*\bar u*v]
=[\bar v*\alpha*v]
=\Phi_v([\alpha]).
$$

中间两处 $u*\bar u$ 都可按命题 2.1 收缩为以 $x$ 为基点的常值路径。用于共轭的 $c$ 以 $y$ 为基点。

</div>

<div data-mb-solution="fundamental-group-product-answer" data-mb-for="fundamental-group-product">

**解答 2.2**　任意一条环路 $\gamma:I\to X\times Y$ 的两个坐标是以 $x,y$ 为基点的环路。反过来，对这样的环路 $\alpha,\beta$，$s\mapsto(\alpha(s),\beta(s))$ 是一条以 $(x,y)$ 为基点的环路。若在两个坐标中各有端点固定同伦，则将两张同伦逐点配对，得到积空间中的端点固定同伦。若已给定积空间里的端点固定同伦，两张投影又给出各自坐标中的端点固定同伦。因此两个对应下降为类上的互逆映射，且路径拼接的公式逐坐标运作，故是群同构。

把 $X,Y$ 都取为圆，第二章算得每个坐标的基本群为 $\mathbb Z$，所以 $\pi_1(S^1\times S^1)\cong\mathbb Z\times\mathbb Z$。两个坐标的整数分别记录在相应圆的生成环路上的指数。

</div>

<div data-mb-solution="fundamental-group-four-edges-answer" data-mb-for="fundamental-group-four-edges">

**解答 2.3**　按照第二章的开集取法，$G_4$ 每一半都可缩，交叠处有四个道路连通分支。推论 2.6 给出三个自由生成元 $L_2=[P_2*\bar P_1]$、$L_3=[P_3*\bar P_1]$、$L_4=[P_4*\bar P_1]$，自由群的关系由字的拼接与逆对消去描述。将 $L_2,L_3,L_4$ 分别送到置换群 $S_3$ 中的 $(12),(23),\operatorname{id}$，由自由群的性质得到一个群同态。$(12)\circ(23)$ 把 $1$ 送到 $2$，而 $(23)\circ(12)$ 把 $1$ 送到 $3$。两个置换不交换，因此 $L_2$ 与 $L_3$ 也不交换。

</div>

<div data-mb-solution="fundamental-group-cylinder-answer" data-mb-for="fundamental-group-cylinder">

**解答 2.4**　$j,r$ 分别把 $y,j(y)$ 送到 $j(y),y$，其中 $rj=\operatorname{id}_Y$。故 $r_*\circ j_*$ 是 $\pi_1(Y,y)$ 的恒等。命题 1.4 中从 $\operatorname{id}_{M_f}$ 到 $jr$ 的同伦固定 $j(Y)$。对一条以 $j(y)$ 为基点的环路，将该同伦限制到环路的像，在环路参数的两端都恒等于 $j(y)$。所以 $(jr)_*$ 是 $\pi_1(M_f,j(y))$ 的恒等。这给出 $j_*\circ r_*=\operatorname{id}$，两张诱导同态互为逆。

</div>

[返回第二章练习](02_fundamental_group_and_van_kampen.md#练习)

## 第三章

<div data-mb-solution="cover-circle-action-answer" data-mb-for="cover-circle-action">

**解答 3.1**　令 $j$ 对应纤维点 $\exp(2\pi i j/m)$。次数为 $k$ 的标准环路为 $t\mapsto\exp(2\pi i kt)$。从第 $j$ 个点出发的提升是 $t\mapsto\exp(2\pi i (j+kt)/m)$，因为取 $m$ 次方得到原环路。终点对应 $j+k$ 模 $m$。其余次数为 $k$ 的环路与这条标准环路端点固定同伦，所以由命题 3.3 得到同一终点。

</div>

<div data-mb-solution="cover-torus-diagonal-answer" data-mb-for="cover-torus-diagonal">

**解答 3.2**　对任何足够短的开弧 $U\subseteq S^1$，可在 $U$ 上选两个连续平方根。若目标为 $(u,v)\in U\times S^1$，则对每个平方根 $z$ 有唯一 $w=v/z$。这两个连续局部逆分别在原像的两个开分支中成立，因为 $z$ 位于 $z\mapsto z^2$ 的两张开片之一。所以 $P$ 为二重覆盖。对两个坐标环路，像分别在两坐标上取次数 $(2,1)$ 和 $(0,1)$。像子群生成于这两个向量，即 $2\mathbb Z\times\mathbb Z$。

</div>

[返回第三章练习](03_covering_spaces.md#练习)

## 第四章

<div data-mb-solution="cw-cylinder-extension-answer" data-mb-for="cw-cylinder-extension">

**解答 4.1**　在 $(0,1)$ 处，$\lambda=2$，像为 $(0,0)$。在 $(3/4,1)$ 处，$\lambda=4/3$，像为 $(1,2/3)$。若 $|x|>0$，比较两个阈值。$1/|x|\le 2/(2-t)$ 等价于 $|x|\ge (2-t)/2$，此时像在侧面；相反的不等式使像在底面。等号时两项同时达到，像在底面的端点。

</div>

<div data-mb-solution="cw-sphere-cell-answer" data-mb-for="cw-sphere-cell">

**解答 4.2**　在圆盘内部用 $u=x/(1-\|x\|)$，其逆为 $x=u/(1+\|u\|)$。令立体投影的逆为

$$
u\longmapsto \frac{(2u,\|u\|^2-1)}{1+\|u\|^2}\in S^n.
$$

当 $\|x\|\to1$，有 $\|u\|\to\infty$，像的前 $n$ 个坐标趋于零，末坐标趋于 $1$，且这一结论与方向无关。故可在全部边界点取北极，以连续方式延拓。所得映射经商给出 $D^n/S^{n-1}\to S^n$ 的连续双射。定义域紧且值域 Hausdorff，故为同胚。

</div>

[返回第四章练习](04_cw_complexes_and_cofibrations.md#练习)

## 第五章

<div data-mb-solution="singular-chain-constant-edge-answer" data-mb-for="singular-chain-constant-edge">

**解答 5.1**　设 $\sigma:\Delta^2\to X$ 常值为 $x$。三条限制边都是常值路径 $c_x$，所以 $\partial\sigma=c_x-c_x+c_x=c_x$。因此常值路径是边界，在 $H_1(X)$ 中为零。

</div>

<div data-mb-solution="singular-homology-components-answer" data-mb-for="singular-homology-components">

**解答 5.2**　两个道路连通分支给出 $H_0(X)=\mathbb Z^2$。设 $x,y$ 分别来自两区间，则 $[x]-[y]$ 生成总系数为零的子群 $\widetilde H_0(X)=\mathbb Z$。每条奇异单纯形的像连通，因此落在一份区间内，且边界也在同一份区间内。链复形是两区间链复形的直和。两者分别可缩，故 $H_1(X)=0$。

</div>

[返回第五章练习](05_singular_homology.md#练习)

## 第六章

<div data-mb-solution="relative-interval-ends-answer" data-mb-for="relative-interval-ends">

**解答 6.1**　区间无正次同调，$H_0(I)=\mathbb Z$。$A$ 的同调仅在零次非零，且 $H_0(A)=\mathbb Z^2$。因而长正合列给出

$$
0\to H_1(I,A)\xrightarrow{\partial_*}\mathbb Z^2
\xrightarrow{(a,b)\mapsto a+b}\mathbb Z\to H_0(I,A)\to0.
$$

所以 $H_0(I,A)=0$，$H_1(I,A)=\mathbb Z$，更高次数均为零。路径 $t\mapsto t$ 的边界为 $[1]-[0]$，生成中间加法同态的核，因此该路径给出 $H_1(I,A)$ 的生成元。

</div>

<div data-mb-solution="relative-circle-mv-answer" data-mb-for="relative-circle-mv">

**解答 6.2**　两段开弧 $U,V$ 都可缩，故相应片段为

$$
0\longrightarrow\widetilde H_1(S^1)
\xrightarrow{\partial_*}\widetilde H_0(U\cap V)
\longrightarrow 0.
$$

取交叠的两分支各一点 $p,q$。沿 $U$ 从 $p$ 走到 $q$，记为 $u$，再沿 $V$ 从 $q$ 走回 $p$，记为 $v$。链 $u+v$ 为闭链，连接像由 $\partial u$ 给出，即 $[q]-[p]$。该点差生成 $\widetilde H_0(U\cap V)$，所以环路生成圆的一次同调。

</div>

[返回第六章练习](06_relative_homology_and_excision.md#练习)

## 第七章

<div data-mb-solution="cellular-degree-m-answer" data-mb-for="cellular-degree-m">

**解答 7.1**　圆上的附着映射将一次绕行送到 $m$ 次绕行。由第七章的拼接等式，它在 $H_1(S^1)$ 上的作用为乘 $m$。胞腔复形为 $\mathbb Z\xrightarrow{m}\mathbb Z\xrightarrow{0}\mathbb Z$，依次在次数 $2,1,0$。若 $m=0$，$H_1$ 与 $H_2$ 都为 $\mathbb Z$。若 $m\ne 0$，$H_1=\mathbb Z/m\mathbb Z$，$H_2=0$。

</div>

<div data-mb-solution="cellular-graph-r-answer" data-mb-for="cellular-graph-r">

**解答 7.2**　每条边从 $a$ 到 $b$ 定向，故每个列向量都是 $(-1,1)^\mathsf{T}$，两个行分别对应 $a,b$。核由系数和为零的向量组成，一组基是 $e_j-e_1$，$2\le j\le r$。不存在二次胞腔，所以这也是 $H_1(G_r)$ 的基。第二章的环路先沿第 $j$ 条边再反向沿第一条返回，产生的胞腔 1 链正是 $e_j-e_1$。

</div>

[返回第七章练习](07_cellular_homology.md#练习)

## 第八章

<div data-mb-solution="cohomology-moore-space-answer" data-mb-for="cohomology-moore-space">

**解答 8.1**　该空间的同调为 $H_0=\mathbb Z$、$H_1=\mathbb Z/m$、$H_2=0$。因 $\operatorname{Ext}^1(\mathbb Z,A)=0$，定理 8.1 给出 $H^1(X;A)\cong\operatorname{Hom}(\mathbb Z/m,A)$。代入 $A=\mathbb Z$ 得零，代入 $A=\mathbb Z/m$ 得 $\mathbb Z/m$。对二次整系数上同调，求值目标 $\operatorname{Hom}(H_2,\mathbb Z)$ 为零，所以 $H^2(X;\mathbb Z)=\operatorname{Ext}^1(\mathbb Z/m,\mathbb Z)=\mathbb Z/m$，最后一步用乘 $m$ 的自由分解。

</div>

<div data-mb-solution="cohomology-torus-kunneth-answer" data-mb-for="cohomology-torus-kunneth">

**解答 8.2**　圆的同调在次数 $0,1$ 均为 $\mathbb Z$，其余为零。因此所有 Künneth 式中的 $\operatorname{Tor}_1$ 项为零。两个零次项的张量产生 $H_0=\mathbb Z$。一次项由次数对 $(1,0)$ 和 $(0,1)$ 的两个张量项给出，故 $H_1=\mathbb Z^2$。次数对 $(1,1)$ 是二维同调的唯一来源，得到 $H_2=\mathbb Z$。

</div>

<div data-mb-solution="cohomology-bockstein-attachment-parity-answer" data-mb-for="cohomology-bockstein-attachment-parity">

**解答 8.3**　胞腔微分从次数二到次数一为乘 $m$，故 $H_1(X_m)=\mathbb Z/m$。由泛系数公式，$H^1(X_m;A)=\operatorname{Hom}(\mathbb Z/m,A)$。当 $4\mid m$ 时，生成元可被送到模四的 $1$，它约化后给出 $u$。于是 $\beta(u)=0$，故 $u^2=0$。当 $m\equiv2\pmod 4$ 时，模四值只能为 $0$ 或 $2$，约化后均为零。由长正合列，$\beta(u)\ne0$，故 $u^2$ 非零。两类偶数给出相同的模二胞腔微分，但杯平方区分了它们。

</div>

[返回第八章练习](08_cohomology_and_products.md#练习)

## 第九章

<div data-mb-solution="duality-orientation-sign-answer" data-mb-for="duality-orientation-sign">

**解答 9.1**　反转定向使每个有向顶维单纯形的系数变号，故基本类变为 $-[M]$。帽积对链是线性的，所以对偶映射在每个次数上乘 $-1$。例如环面上横向上同调类 $u$ 对原来的定向给出正向纵环路；对反向定向给出负向纵环路。

</div>

<div data-mb-solution="duality-even-rank-answer" data-mb-for="duality-even-rank">

**解答 9.2**　令 $B(u,v)=\langle u\smile v,[M]\rangle$。由杯积的分次交换性，该形式在有理数上反对称。对任意非零 $u$，定理 9.3 给出非零的 $u\frown[M]\in H_1(M;\mathbb Q)$。有理系数的求值将一次上同调识别为一次同调的对偶，可由定理 8.1 的证明在域上直接得到。故可取某个 $v$ 使 $B(u,v)=\langle v,u\frown[M]\rangle\ne0$。所以该反对称形式非退化。设矩阵大小为 $d$，则 $\det B=\det B^\mathsf{T}=\det(-B)=(-1)^d\det B$。非零行列式在有理数上迫使 $d$ 为偶数。

</div>

[返回第九章练习](09_orientation_and_duality.md#练习)

## 第十章

<div data-mb-solution="fibration-product-boundary-answer" data-mb-for="fibration-product-boundary">

**解答 10.1**　设 $F$ 的基点是 $f_0$，则 $B$ 中的基立方体 $\beta$ 可提升为 $u\mapsto(\beta(u),f_0)$。顶面依然取基点，所以连接同态为零。任意带基点立方体到 $B\times F$ 由两个坐标的带基点立方体唯一确定，边界固定的同伦也逐坐标成对，沿第一坐标拼接同样逐分量运作。因此 $\pi_n(B\times F)\cong\pi_n(B)\times\pi_n(F)$。

</div>

<div data-mb-solution="fibration-null-section-answer" data-mb-for="fibration-null-section">

**解答 10.2**　对任意带基点立方体 $\beta:I^n\to B$，可取提升 $s\beta$。它的整个边界取 $e$，故在纤维中的顶面代表零。连接同态与所取提升无关，于是 $\partial[\beta]=0$。等价地，$p_*s_*=\operatorname{id}$，由正合性得 $\ker\partial=\pi_n(B,b)$。

</div>

[返回第十章练习](10_higher_homotopy_and_fibrations.md#练习)

## 第十一章

<div data-mb-solution="whitehead-weak-contractible-answer" data-mb-for="whitehead-weak-contractible">

**解答 11.1**　映射 $X\to *$ 在道路分支上为双射，并且在每个正次同伦群上诱导零群到零群的同构。由 Whitehead 定理，它是同伦等价，因此 $X$ 可缩。CW 条件在证明中保证可以沿特征圆盘把边界已变好的映射逐层延拓，并用弱拓扑使逐层构造给出整体连续同伦。

</div>

<div data-mb-solution="hurewicz-sphere-generator-answer" data-mb-for="hurewicz-sphere-generator">

**解答 11.2**　Hurewicz 同态按定义把 $[\operatorname{id}_{S^n}]$ 送到球面的定向基本类。该类生成 $H_n(S^n)=\mathbb Z$。由胞腔逼近，$S^n$ 是 $(n-1)$ 连通的，故定理 11.4 使 Hurewicz 同态成为同构。若自映射的同调度数为零，则它将基本类送到零，所以其带基点同伦类为零。

</div>

[返回第十一章练习](11_whitehead_hurewicz_and_postnikov.md#练习)

## 第十二章

<div data-mb-solution="serre-hopf-coefficients-answer" data-mb-for="serre-hopf-coefficients">

**解答 12.1**　模 $2$ 的 $E^2$ 页在 $(0,0),(2,0),(0,1),(2,1)$ 各有一个 $\mathbb F_2$。唯一可能的箭头为 $d_2:E^2_{2,0}\to E^2_{0,1}$。总空间 $S^3$ 的 $H_1,H_2$ 均为零，所以该箭头既无核又无余核，因而为同构。稳定页仅 $(0,0),(2,1)$ 非零，各等于 $\mathbb F_2$。

</div>

<div data-mb-solution="serre-rotation-torus-answer" data-mb-for="serre-rotation-torus">

**解答 12.2**　旋转通过同伦 $z\mapsto e^{it\theta}z$ 与恒等相连，故在纤维同调上的输运为恒等。两行都在 $p=0,1$ 各有一个 $\mathbb Z$，因为底空间为圆。没有 $r\ge2$ 的微分，故总次数 $0,2$ 各只有一个 $\mathbb Z$。总次数一处有短正合列 $0\to\mathbb Z\to H_1\to\mathbb Z\to0$，选取右侧生成元的一个提升得到截面。因此 $H_1=\mathbb Z^2$。

</div>

<div data-mb-solution="serre-three-edge-local-coefficients-answer" data-mb-for="serre-three-edge-local-coefficients">

**解答 12.3**　用各边在起点的系数来记边坐标。第一、第二条边的终点系数原样传输，第三条边的终点系数要作用 $T_q$。故 $A_q^3\to A_q^3$ 的边界为

$$
(a_0,a_1,a_2)\longmapsto(T_q a_2-a_0,\ a_0-a_1,\ a_1-a_2).
$$

循环要求三个边坐标相同且被 $T_q$ 固定，所以 $E^2_{1,q}=\ker(T_q-1)$。对余核先模掉前两条边的边界，便把三个顶点的系数副本识别起来。第三条边的边界在这个商上是 $(T_q-1)a_2$，故 $E^2_{0,q}=\operatorname{coker}(T_q-1)$。这里只有两列，后续没有非零微分。

</div>

[返回第十二章练习](12_serre_spectral_sequence.md#练习)

## 第十三章

<div data-mb-solution="simplicial-interval-realization-answer" data-mb-for="simplicial-interval-realization">

**解答 13.1**　一张 $m$ 单纯形是 $\alpha:[m]\to[1]$。由几何实现的识别，$[\alpha,t]=[\operatorname{id}_{[1]},\alpha_*t]$。因此 $[\alpha,t]\mapsto\alpha_*t\in\Delta^1$ 是连续映射，其逆为 $u\mapsto[\operatorname{id}_{[1]},u]$，逆连续性由定义商映射在一张单纯形上的限制给出。两个顶点单纯形送到 $\Delta^1$ 的两个端点，恒等 1 单纯形送到整条闭区间。

</div>

<div data-mb-solution="simplicial-nerve-nonkan-answer" data-mb-for="simplicial-nerve-nonkan">

**解答 13.2**　取顶点次序 $(0,1,0)$，令边 $01$ 为 $0\to1$，边 $02$ 为 $0$ 的恒等箭头。这提供一个缺边 $12$ 的外角。若有填充，必须提供箭头 $1\to0$，但该有序集里不存在这样的箭头。另一方面，2 维内角只给两条首尾相接的箭头，取复合即可唯一填充。故该例的内角均可填而外角存在失败。

</div>

[返回第十三章练习](13_simplicial_sets_and_realization.md#练习)

## 第十四章

<div data-mb-solution="homotopy-pullback-omega-sphere-answer" data-mb-for="homotopy-pullback-omega-sphere">

**解答 14.1**　同伦拉回为 $\Omega S^2$。引理 14.1 把带基点映射 $I\to\Omega S^2$ 转成在整个正方形的边界都取球面基点的映射，因此 $\pi_1(\Omega S^2,c)\cong\pi_2(S^2)$。由 Hopf 纤维化或第十一章的 Hurewicz 计算，后一个群为 $\mathbb Z$。

</div>

<div data-mb-solution="homotopy-pushout-sphere-answer" data-mb-for="homotopy-pushout-sphere">

**解答 14.2**　公式 $(x,t)\mapsto(\sin(\pi t)x,\cos(\pi t))$ 在 $t=0$ 取北极，在 $t=1$ 取南极，因而尊重双映射柱识别。对任一非极点，末坐标唯一确定 $t\in(0,1)$，前 $n$ 个坐标除以 $\sin(\pi t)$ 唯一给出 $x$。所以诱导映射连续且双射。双映射柱是紧空间的商，$S^n$ 为 Hausdorff 空间，故是同胚。

</div>

[返回第十四章练习](14_homotopy_limits_and_colimits.md#练习)

## 第十五章

<div data-mb-solution="spectra-sphere-stable-range-answer" data-mb-for="spectra-sphere-stable-range">

**解答 15.1**　对 $S^\ell$ 取 Freudenthal 定理中的 $r=\ell$。同构条件为 $\ell+3<2\ell-1$，即 $\ell>4$，故 $\ell\ge5$ 可用。在这些层之后，序列中的每个箭头都是同构，尾部又是余终的，所以稳定群可在任意这一层直接读取。

</div>

<div data-mb-solution="spectra-moore-field-answer" data-mb-for="spectra-moore-field">

**解答 15.2**　将 Moore 谱的余纤维序列与 $H\mathbb F_p$ 作楔积后，只有次数 $0$ 的两项 $\,\mathbb F_p\xrightarrow{m}\mathbb F_p\,$ 参与。令 $C=H\mathbb F_p\wedge M_m$，则 $\pi_1(C)$ 为该同态的核，$\pi_0(C)$ 为其余核，其余次数为零。若 $p\mid m$，这两个群各为 $\mathbb F_p$；若 $p\nmid m$，乘 $m$ 可逆，所以所有稳定同伦群为零。

</div>

[返回第十五章练习](15_suspension_and_spectra.md#练习)

## 第十六章

<div data-mb-solution="generalized-sphere-shift-answer" data-mb-for="generalized-sphere-shift">

**解答 16.1**　球面以唯一 0 胞腔为基点，并有唯一 $d$ 胞腔。约化胞腔链的谱序列因此只有 $p=d$ 一列，$E^1_{d,q}=\pi_q(E)$。无进出微分，总次数 $n$ 也只有一个过滤商，故 $\widetilde E_n(S^d)\cong\pi_{n-d}(E)$。用 $S^d=\Sigma^d S^0$ 与悬挂同构，即得同一答案。

</div>

<div data-mb-solution="generalized-moore-coprime-answer" data-mb-for="generalized-moore-coprime">

**解答 16.2**　$q=0$ 行为 $\mathbb Z/\ell\xrightarrow{m}\mathbb Z/\ell$，其中 $m$ 与 $\ell$ 互素，故该箭头为同构，$E^2_{1,0}=E^2_{2,0}=0$。总次数一只有零行的 $(1,0)$ 项，所以 $\widetilde{(M_\ell)}_1(P_m)=0$。总次数二还要看 $(1,1)$ 项。第 16.3 节用 $\pi_j(M_\ell)$ 被 $\ell^2$ 消去说明乘 $m$ 在每一行都可逆，故进一步得到所有次数均为零。

</div>

<div data-mb-solution="ahss-moore-split-comparison-answer" data-mb-for="ahss-moore-split-comparison">

**解答 16.3**　$\pi_0 E'=\pi_1 E'=\mathbb F_2$，两个相关行的胞腔微分均为零。故 $E^\infty_{1,1}=E^\infty_{2,0}=\mathbb F_2$，与 $M_2$ 系数在总次数二的稳定项相同。谱楔积保持有限楔和，对两个系数谱分别取同调，得到 $\widetilde E'_2(P)=\widetilde H_2(P;\mathbb F_2)\oplus\widetilde H_1(P;\mathbb F_2)\cong(\mathbb Z/2)^2$。一骨架在第一分量的二次同调为零，在第二分量的一次同调上给出同构，因此第二分量就是较低的过滤项。这个短正合列由第一分量给出截面，$M_2$ 系数的短正合列则由 $\mathbb Z/4$ 给出非分裂扩张。稳定页在两种情况下记录了同样的过滤商。

</div>

[返回第十六章练习](16_generalized_homology_and_ahss.md#练习)

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解答 17.1。** $T=-1$ 时微分为乘 $-2$。它的核为零，像为 $2\mathbb Z$，故 $H_1=0$、$H_0\cong\mathbb Z/2$。$T=1$ 时微分为零，故 $H_0,H_1$ 都为 $\mathbb Z$。两种链复形都只有这两个次数，没有其他非零同调。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解答 17.2。** 记标准基为 $e_1,e_2$。$T-\mathrm{id}$ 作用为 $(a,b)\mapsto(b,0)$，故核为一次链中的 $\mathbb Ze_1$，像为零次链中的 $\mathbb Ze_1$。因此 $H_1\cong\mathbb Z$ 由 $e_1$ 的循环生成，$H_0\cong\mathbb Z$ 由陪集 $[e_2]$ 生成；二者的代表处于不同链次数。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解答 17.3。** 两条边分别贡献 $T_1-\mathrm{id}=-2$ 与 $T_2-\mathrm{id}=0$，所以 $d_1:\mathbb Z^2\to\mathbb Z$ 是 $(a,b)\mapsto -2a$。它的核由第二条边的单位系数生成，给出 $H_1\cong\mathbb Z$；它的像是 $2\mathbb Z$，给出 $H_0\cong\mathbb Z/2$。没有更高胞腔。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解答 17.4。** 设提升顶点为 $v$，旧边界为 $\partial b=v(t-1)$。右线性给出 $\partial(b\cdot t^j)=v(t-1)t^j$，因此在新提升坐标下，微分是 $d'_1=(T-\mathrm{id})T^j$。从新坐标到旧坐标，次数一的映射是 $T^j$、次数零的映射是恒等，因为 $(b\cdot t^j)\otimes m=b\otimes T^jm$。等式 $d_1T^j=d'_1$ 给出交换方块，且两竖直映射都可逆，故这是链同构。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解答 17.5。** 原链的 $H_1=\ker(2:\mathbb Z\to\mathbb Z)=0$，所以先取同调给出 $H_1\otimes_{\mathbb Z}\mathbb Z/2=0$。先张量则得到零微分 $\mathbb Z/2\to\mathbb Z/2$，其一次同调为 $\mathbb Z/2$。虽然链模都是自由模，原链的 $H_0=\mathbb Z/2$ 并不投射：若 $\mathbb Z\to\mathbb Z/2$ 的商映射有截面，截面的像便须有非零的二阶元素，而 $\mathbb Z$ 没有这样的元素。这正是引理中关于同调模的假设不能删掉的地方。

</div>

[返回第十七章习题](17_local_coefficients_and_equivariant_cellular_chains.md#习题)

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解答 18.1。** 普通链为 $\mathbb Z\xrightarrow{2}\mathbb Z\xrightarrow{0}\mathbb Z$，其中显示从次数二向零排列。故按次数 $0,1,2$ 读出的同调为 $(\mathbb Z,\mathbb Z/2,0)$：第一项是零映射的余核，第二项是 $\mathbb Z/2\mathbb Z$，第三项是乘 $2$ 的核。符号链为 $\mathbb Z\xrightarrow{0}\mathbb Z\xrightarrow{2}\mathbb Z$，同次序的结果为 $(\mathbb Z/2,0,\mathbb Z)$；顶次的单位生成元没有上行边界。高次在两种情形都为零。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解答 18.2。** 对径映射在 $S^3$ 上的次数为 $(-1)^4=1$，故定向局部系数是普通整系数。其次数 $3,2,1$ 的微分依次为 $0,2,0$，故 $H_3\cong H_0\cong\mathbb Z$，$H_2=0$，$H_1\cong\mathbb Z/2$。符号系数的微分依次为 $2,0,2$，得 $H_3=0$，$H_2\cong\mathbb Z/2$，$H_1=0$，$H_0\cong\mathbb Z/2$。高于三次均为零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解答 18.3。** 在 $\mathbb F_2$ 中两种作用相同，且 $2=0$，每个微分为零。故在 $0\le j\le n$ 的每个次数都有一份 $\mathbb F_2$。在 $\mathbb F_3$ 中乘 $2$ 可逆；对于任何中间次数，或本次微分可逆而核为零，或从下一个次数进来的微分可逆而像为整个链模，因此中间同调全部为零。平凡作用下一次微分为零，故 $H_0=\mathbb F_3$；顶次仅在 $n$ 奇时为 $\mathbb F_3$。符号作用下一次微分乘 $2$，故 $H_0=0$；顶次仅在 $n$ 偶时为 $\mathbb F_3$。高于 $n$ 的次数在各情形都为零。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解答 18.4。** 标准球面包含 $S^2\hookrightarrow S^3$ 与对径变换交换，因而将同一符号模的张量链相连；一次和二次等共有胞腔按相同的提升和定向取基，包含在这些度数的坐标上是恒等。符号二次微分为零。源空间没有三次胞腔，所以二次同调为 $\mathbb Z$；目标空间新添的三次微分是乘 $2$，故将二次生成元的偶数倍变成边界。诱导映射就是 $\mathbb Z\to\mathbb Z/2$ 的取余。右侧定向系数是平凡的，限制到左侧也仍是平凡的；它并非源所用的符号系数。把右侧换成定向系数就失去了此处让同一系数沿包含映射继承的条件，不能用原链图计算。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解答 18.5。** 若连续两个微分都用 $1+\tau$，复合在群环中为 $(1+\tau)^2=2(1+\tau)\ne0$。这确实非零，因为 $1,\tau$ 是群环的两个整线性基向量；甚至代到普通整系数也会得到乘 $4$。真正反转第 $j$ 个 $e_j$ 的定向，是将第 $j$ 次的坐标乘 $-1$，同时也反转其对径译本。进入和离开该次数的微分矩阵因此各多一个整体负号（若某一侧不存在则无该项），其复合仍为零。新旧坐标链在第 $j$ 次取负、其他次数取恒等给出链同构。

</div>

[返回第十八章习题](18_projective_space_and_twisted_orientation_homology.md#习题)

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**1.** 两个坐标各有二、三个原像，故覆盖次数六。$H_0$ 上 $p_*$ 恒等，$\tau_p$ 乘六。$H_1$ 上以两个坐标圈为基，$p_*$ 为 $\operatorname{diag}(2,3)$；由 $p_*\tau_p=6I$，得 $\tau_p=\operatorname{diag}(3,2)$。$H_2$ 上每层保持给定定向，覆盖度数为六（也可对 $H_1$ 取外平方），所以 $p_*$ 乘六、$\tau_p$ 为恒等。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**2.** 总空间同调为 $H_k(B;R)^{\oplus d}$。每条底单形在每一副本各有一个提升，故 $\tau_p(y)=(y,\ldots,y)$；每个副本都按恒同映射推向底空间，所以 $p_*$ 将各项相加。它们复合为 $d\,y$，与总空间是否连成一片无关。正则覆盖的后续群平均定理另用了连通假设；这里仅用提升的总和。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**3.** 给一条底单形 $\sigma$ 选一个顶点。三层全部提升，只需选出该顶点在最高层的一个原像；逐层提升则依次选它在中间各层的相容原像，最后选最高层原像。每个最高层点沿各覆盖往下投，唯一确定一列相容选择。反之，任一相容选择的最后一项就是最高层原像，决定唯一提升，所以对应是双射，不可能重复计数。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**4.** 对径映射在球面上由 $\mathbb R^{n+1}$ 的 $-I$ 限制，度是 $\det(-I)$ 的符号 $(-1)^{n+1}$。因而它在 $H_0(S^n;\mathbb Q)$ 恒等，在顶维同调按该符号乘，其他正维同调为零。$2$ 在 $\mathbb Q$ 中可逆，定理 19.2 给底空间零维为 $\mathbb Q$；当 $n$ 为奇数，顶维另有 $\mathbb Q$，当 $n$ 为偶数，所有正维有理同调都为零。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**5.** 盖换是有限角度的圆周旋转，同伦于恒等，所以整个 $H_1(S^1;\mathbb F_\ell)\cong\mathbb F_\ell$ 都不变。向下映射原来在整数系数乘 $\ell$，模 $\ell$ 变成零；转移原来为恒等，模 $\ell$ 仍为恒等。于是从不变量向底空间的 $\pi_*$ 仍是零，不是同构，因为此时没有可用来归一化转移的 $1/\ell$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**1.** 每个零维单形有 $d$ 个提升，常数上链一在每个提升都取一，故 $\operatorname{Tr}_p(1)=d$。若 $d\ne1$ 在所用系数环中成立，这已经排除含幺环同态。投影公式只保证 $\operatorname{Tr}_p(p^*a\smile b)=a\smile\operatorname{Tr}_p b$，例如令 $b=1$ 给 $\operatorname{Tr}_p p^*a=d a$；并不允许把任意两个总空间因子都拆成各自转移的乘积。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**2.** 拉回在三条坐标生成元上分别乘 $2,3,5$，故在 $a\smile b$ 上乘六，在 $a\smile b\smile c$ 上乘三十。覆盖次数三十，并且在整系数上 $\operatorname{Tr}_p p^*=30\,\mathrm{id}$。二次群无挠，因此由 $6\operatorname{Tr}_p(a\smile b)=30(a\smile b)$ 得转移乘五；顶维同理得到 $\operatorname{Tr}_p(a\smile b\smile c)=a\smile b\smile c$。等式右边的生成元属于底空间，左边的输入属于总空间。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**3.** $x$ 坐标平移半圈，故无点固定，且两次作用为恒等，所以是自由的二元作用。记总空间一次类为 $a,b,c$，它们分别变为 $a,-b,-c$。由于环面有理上同调是这三个一次类的外代数，不变类各次的基依次为
$$
1,\quad a,\quad b\smile c,\quad a\smile b\smile c,
$$
更高次为零。由定理 20.2，底空间环由一次类 $A$ 和二次类 $B$ 生成，拉回分别为 $a$ 和 $b\smile c$，满足 $A^2=B^2=0$，而 $A\smile B$ 生成三次群。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**4.** 此平均投影为 $\tfrac12(\mathrm{id}+\gamma^*)$。$b,c$ 都变号，平均各为零；然而 $b\smile c$ 变为 $(-b)\smile(-c)=b\smile c$，平均后仍是同一个非零类。故平均两因子再相乘得到零，先相乘再平均却非零，投影不保乘法。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**5.** 次数一的拉回来自同调向下映射乘 $\ell$ 的对偶，所以在 $\mathbb F_\ell$ 中为零；上同调转移是同调转移的对偶，在圆周一维为恒等，故也仍为恒等映射。盖换由圆周旋转给出，所有一次类都不变，但非零的一次类不可能属于拉回的像。这正是缺少可用的 $1/\ell$ 时，不变量环同构不能照搬的情形。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** $A,C$ 都闭，且 $|A|=p$，故 $d(AV)=(-1)^p A\,dV=(-1)^p ABC$，而 $d(UC)=dU\cdot C=ABC$；乘上第二项的 $(-1)^{p+1}$ 即抵消。改为 $B+dT$ 后，先取
$$
U'=U+(-1)^p AT,\qquad V'=V+TC.
$$
由于 $A,C$ 闭，$dU'=AB+A\,dT$、$dV'=BC+dT\,C$，正是所需的两份原像。新闭链与原闭链的差为 $ATC+(-1)^{p+1}(-1)^p ATC=0$。这一次不只在上同调上相等，选用这对填法时两份闭链实际相同。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** $x^2=0$ 已是链上的等式。因此 $U,V$ 可以各取任意一次元素，而 $p=1$ 时新代表为 $xV+Ux$。一次空间的基为 $x,y,z$，所以所有结果恰是 $\operatorname{span}_{\mathbb R}\{[xy],[xz]\}$：例如取 $U=0,V=y$ 得 $[xy]\ne0$，取二者都零得 $0$。这与形式性相容，因为判据是三重积的**整个集合不包含零**时才排除形式性，不能只看其中一次填法产生了非零。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 一次空间中 $du=xy$ 非零，另外两生成元闭，故 $[x],[y]$ 是 $H^1$ 的基。二次有 $xy,xu,yu$ 三个基元，由外代数关系可知它们都闭，而边界只有 $xy$ 一维，故 $H^2$ 由 $[xu],[yu]$ 张成。对 $\langle[x],[y],[x]\rangle$ 取 $U=u,V=-u$，因为 $yx=-xy$，故 $M=-xu+ux=-2xu$。不定性仍为零（一阶类乘积皆零），所以整个积是 $\{-2[xu]\}$。相比之下，$\langle[x],[x],[y]\rangle$ 等于 $\{[xu]\}$。两者都非零，但交换输入会改变结果，不能把它当作普通交换乘法。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 在 $\Lambda(x)$ 中没有二次元素，故三重积是 $\{0\}$。在 $\Lambda(x,y)$ 中，取 $U=0,V=y$ 可得 $xy\ne0$，而两个任意一次填法的结果都只可能是 $xy$ 的倍数。因此目标三重积是 $\mathbb R[xy]$，严格包含来源的像。

一般地，映射总将某份定义数据送成目标中的一份定义数据，由此得到一个共同的陪集起点。如果在次数 $q+r-1$ 与 $p+q-1$ 的上同调映射都满射，目标的两个不定性乘积项分别是来源对应项的全像。于是共享起点之外的整份不定性也相同，便得到等号。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 选中间闭代表 $B=0$（处于其规定次数）。这使 $AB=BC=0$ 在链上已经成立，可取 $U=V=0$，从而产生结果 $0$。因此三重积总有定义，而定理 21.1 给出以零为起点的陪集，正是 $I(a,c)$。若不定性空间非零，另一些填法确实可以制造出非零值；不过该集合仍包含零，所以没有得到阻挡形式性的非零商类。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 结合律的参数计算已在正文给出，令复合为单位元立即得
$$
T_{m,n,k}^{-1}=T_{-m,-n,-k+mn}.
$$
令 $A=T_{1,0,0},B=T_{0,1,0}$。则 $AB=T_{1,1,1}$，$BA=T_{1,1,0}$，且竖直平移居于中心，因此 $ABA^{-1}B^{-1}=(AB)(BA)^{-1}=T_{0,0,1}$。拉回 $\eta$ 时，$x\,dy$ 变成 $(x+m)dy$，而 $dz$ 变成 $dz+m\,dy$；相减仍为 $x\,dy-dz$，所以它可下降到商上。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 由命题 22.2，任意闭一形式的类由 $[\alpha],[\beta]$ 线性生成。所以该形式与 $a\alpha+b\beta$ 的差恰当，在任何闭纤维上的积分为零；而 $\alpha,\beta$ 在竖直纤维的切向量上也给零，故原周期为零。也可以将正向纤维在普遍覆盖上看成至 $T_{0,0,1}$ 的路径；前题表明对应元素是交换子，所以它在同调中为零，闭一形式的周期读不到它。

沿固定 $x,y$ 的正 $z$ 纤维，$\eta=-\mathrm dz$，一周给 $-1$。它不与上面的结论冲突，因为 $\eta$ 并不闭，$d\eta=\alpha\wedge\beta$，故对它积分不只由闭路的同调类决定。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 自己重复出现的两个楔积为零。另两项有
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

**解。** 对一般 $\nu$，整数变换的复合仍封闭，第三参数的额外项为 $\nu m n'$，自由和恰当的检验同旧例。改用 $\eta_\nu=\nu x\,dy-dz$ 后，它由相消仍可下降，而 $d\eta_\nu=\nu\alpha\wedge\beta$。沿竖直圆平均的证明不变；连接箭头现在乘 $[\nu\,dx\wedge dy]$。当 $\nu\ne0$ 时，基面零次到二次的这个箭头在实系数下仍为同构，所以 $H^1$ 与 $H^2$ 的基仍分别为 $\alpha,\beta$ 和 $\alpha\wedge\eta_\nu,\beta\wedge\eta_\nu$。一次积都为零，且 $\alpha\wedge\beta$ 以 $\eta_\nu/\nu$ 为原像；于是 $\langle[\alpha],[\alpha],[\beta]\rangle=\{[\alpha\wedge\eta_\nu/\nu]\}\ne\{0\}$，其唯一代表类非零，所以不形式。

若 $\nu=0$，所有识别是坐标独立的整数平移，所得是 $\mathbb T^3$。依次平均三个方向保留上同调，且平均的像是常系数形式；它们构成微分为零的外代数子复形，由包含即可看出形式性。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** $u\wedge u=0$，而 $u\wedge v=(ae-bc)\alpha\wedge\beta=(ae-bc)d\eta$。故可取 $U=0,V=(ae-bc)\eta$，给
$$
\langle[u],[u],[v]\rangle=\{(ae-bc)[u\wedge\eta]\}.
$$
它确为单元素：任意两个一次上同调类的乘积为零，所有不定性都消失。若行列式 $ae-bc=0$，结果包含且只包含零。若行列式非零，则 $(a,b)\ne(0,0)$，因 $[\alpha\wedge\eta]$、$[\beta\wedge\eta]$ 是二次基，$[u\wedge\eta]$ 非零，故结果不含零。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 同时反转用于比较的环境方向，不会把原先保持方向的变换变成反向变换，因此 $\chi$ 不变。保持 $s$ 自身定向时，$o_s\wedge o_{D(s)}$ 必须随环境定向反转，故每个 $D(s)$ 都变号；$\varepsilon_p$ 只依赖次数，因而在固定的系数坐标中，整条对应 $\varepsilon_p\Phi_p$ 在每次也变号。另一方面，把 $\mathbb Z^\chi$ 识别为局部定向群时，整数 $1$ 的对应生成元由所取的覆盖定向决定，它现在也变号。这样取向链与系数各负一次，顶次基本类仍给每点相同的局部生成元张量，故并未改变几何上带定向系数的基本类。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 记标准基为 $e_1,e_2$。一次胞腔边界是 $T-I$，送 $(x,y)$ 到 $(2y,0)$，因此 $H_1=\mathbb Z e_1$，$H_0=\mathbb Z[e_2]\oplus(\mathbb Z/2)[e_1]$。对一次边 $a$ 的提升，$\partial a=v\cdot t-v$，而对零次上链必须使用 $\varphi(v\cdot t)=T^{-1}\varphi(v)$。所以 $\delta$ 由 $T^{-1}-I$ 给出，送 $(x,y)$ 到 $(-2y,0)$，从而 $H^0=\mathbb Z e_1$，$H^1=\mathbb Z[e_2]\oplus(\mathbb Z/2)[e_1]$。圆周可定向，$\chi=1$，这就核对了两种次数的对偶。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 记 $\tau$ 为对径变换，则 $\tau^{-1}=\tau$，所以作用在上链的逆约定在这里不改变矩阵。上边界 $\delta^p$ 由原来的 $\partial_{p+1}$ 给出。普通系数下，$\delta^p$ 在 $p$ 奇时乘 $2$，在 $p$ 偶时为零。因此 $H^0=\mathbb Z$，全部正偶数次直到 $2r$ 都是 $\mathbb Z/2$，奇数次为零。符号系数下，$\delta^p$ 在 $p$ 偶且 $p<2r$ 时乘 $2$，在 $p$ 奇时为零，因此奇数次 $1,3,\ldots,2r-1$ 为 $\mathbb Z/2$，顶次 $H^{2r}=\mathbb Z$，其余都为零。

定向系数是符号系数。第一列普通上同调的零次 $\mathbb Z$ 在符号同调的顶次出现，普通上同调的所有正偶数次 $\mathbb Z/2$ 对应符号同调从零到 $2r-2$ 的各偶次；把系数再扭一次后，第二列符号上同调的顶次 $\mathbb Z$ 对应普通零次同调，奇数次对普通奇数次。两个配对都符合 (23.4)，且高于 $2r$ 的各群为零。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 先允许 $a$ 的作用为任意自同构 $A$，保持 $b$ 无作用。一条边给 $\partial_1(u,v)=(A-I)u$。沿方形四段的系数贡献依次是 $(m,0),(0,Am),(-m,0),(0,m)$：走过 $a$ 以后为 $Am$，走完反向 $a$ 后恢复 $m$，反向段以其终点的 $m$ 作为正向边坐标再变号。因此 $\partial_2(m)=(0,(A+I)m)$。这给出
$$
H_2=\ker(A+I),\qquad H_1=\ker(A-I)\oplus\operatorname{coker}(A+I),
\qquad H_0=\operatorname{coker}(A-I).
$$
取 $A=T$，$T-I$ 送 $e_2$ 到 $e_1$，而 $T+I$ 的两个列向量是 $2e_1$ 和 $e_1+2e_2$。后者行列式为 $4$，商中由第二关系消去 $e_1$ 留下且恰好留下 $4e_2=0$。因此 $H_2=0,\ H_1=\mathbb Z\oplus\mathbb Z/4,\ H_0=\mathbb Z$。扭曲时用 $A=-T$，两张矩阵 $A+I,A-I$ 分别变为 $-(T-I),-(T+I)$，故 $H_2=\mathbb Z,\ H_1=\mathbb Z,\ H_0=\mathbb Z/4$。最后 (23.4) 把未扭曲的 $H^0,H^1,H^2$ 依次给成 $\mathbb Z,\mathbb Z,\mathbb Z/4$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 使用连通空间零次的定义：零上闭链沿任一路径传输不变，所以在一个基点取值后，其值恰需被所有回路固定，即 $H^0(X;N)=N^G$。零同调中，每条路径的边界把一个点的系数与另一端传输后的系数辨认；先用路径把所有点的系数搬回基点，再用闭路辨认，便得 $H_0(X;N)=N_G=N/\langle gn-n\rangle$。用 (23.4) 给 $H^0(X;M^\chi)$ 与 $H_n(X;M)$ 作对应（两次扭曲相消），再给 $H^n(X;M)$ 与 $H_0(X;M^\chi)$ 作对应即可。

不可定向时有元素作用为 $-1$，其余作用也是 $\pm1$；因此对平凡整数模的扭曲，不变量为零，余不变量为 $\mathbb Z/2$，即 $H_n=0,H^n=\mathbb Z/2$。对平凡 $\mathbb Z/4$ 的扭曲，不变量是 $\{0,2\}$，余不变量是 $\mathbb Z/4$ 模去同一二阶子群，两顶次群都为 $\mathbb Z/2$。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 自由生成元上的 $1/7$ 可提升到有理字符，因此不影响 Bockstein 像。另两项的阶分别是 $4$ 和 $3$；消灭整个限制字符必须同时消灭两项，所以最小正整数是 $12$。由定理 24.1 证明中的识别，$a$ 的阶为 $12$。在指定帽积类上的值等于 $3/4+2/3=17/12$，故
$$
\lambda_X(a,b)=(-1)^{(p-1)q}\frac{5}{12}\pmod{\mathbb Z}.
$$
这里的符号来自把 Bockstein 原像与 $b$ 交换成帽积给定的次序，不是自配对时的对称性符号。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 当 $p=q$ 为奇数时，(24.3) 给 $\lambda_X(a,a)=-\lambda_X(a,a)$，所以两倍为零。如果 $a$ 的阶为奇数 $d$，双线性还给 $d\lambda_X(a,a)=0$。因为 $2$ 与 $d$ 互素，该值只能为零。若整个非零挠群为奇数阶循环群，取生成元 $a$，则它与任意元素 $ka$ 的配对都是 $k\lambda_X(a,a)=0$。这使 $a$ 落在配对的根基中，与完美性矛盾。仅由奇次交换符号不能断言偶阶挠元的自配对全为零，因为 $\mathbb Q/\mathbb Z$ 有非零的二阶元。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 以 $g=\overline{e_1}$，第一列给 $\overline{e_2}=-2g$，第二列给 $g+2\overline{e_2}=-3g=0$。商群的阶为行列式绝对值 $3$，所以 $g$ 确为三阶生成元，且 $\overline{e_2}=g$。逆矩阵为
$$
Q^{-1}=\frac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$
故 $\lambda_X(g,g)=-2/3=1/3$ 模整数，$\lambda_X(\overline{e_2},g)=1/3$，两值相同也和 $\overline{e_2}=g$ 一致。任意两个类写成 $ug,vg$ 后，值为 $uv/3$ 模整数。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 已知 $\lambda_X(x,x)=-1/8$，所以 $\lambda_X(2x,3x)=-6/8=1/4$ 模整数。元素 $kx$ 与 $\langle 2x\rangle$ 正交当且仅当与生成元 $2x$ 正交，即 $-2k/8$ 为整数，故正交补为 $\langle 4x\rangle$。它已包含在 $\langle 2x\rangle$ 内，因此限制配对的根基正是这个二阶子群，不是完美配对。整体配对完美不意味着在每个子群上限制后仍完美。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 加一维块 $(1)$ 后，其商群贡献 $\mathbb Z/\mathbb Z=0$，而负逆矩阵多出的那一项对两整数坐标的乘积总是整数，所以旧配对保持不变。一般情况下，约去 $Qw$ 只改变一个整数：例如左变量多出 $Qw$ 的贡献是 $-w^{\mathsf T}Q^{\mathsf T}Q^{-1}v=-w^{\mathsf T}v$。因此公式确在商上定义。若 $u$ 和每个类的值都为零，可依次令 $v$ 为每个标准基元，得 $u^{\mathsf T}Q^{-1}$ 的每个坐标都是整数。因 $Q$ 对称，这等价于 $Q^{-1}u$ 是整数列，于是 $u\in Q\mathbb Z^d$，其类为零。有限商和其字符群有相同阶，故非退化也给出完美性；这个论证只用整数矩阵，而不假设存在相应流形。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 在模四胞腔上链中，零次到一次的微分为零，一次到二次为乘二。因此一次闭上链只能取值 $0$ 或 $2$，二者约化到模二都给零，不能提升 $\mathbb{RP}^2$ 的非零一次类。为计算连接，从一阶胞腔取整提升一，其余边界是二；除二给二阶胞腔上的一。保留整系数时，这个一是 $H^2(\mathbb{RP}^2;\mathbb Z)=\mathbb Z/2$ 的生成元；再约化到模二，仍是对应的二次生成元。因此两个 Bockstein 在本例都非零，但值域不一样。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 两条圆周的生成元都有整数提升，所以各自的模二拉回也有整数闭提升；因此 $\beta_2(a)=\beta_2(b)=0$，加法性给 $\beta_2(a+b)=0$。整闭提升的杯积仍闭，也提升 $ab$，或者直接用（25.3）得 $\beta_2(ab)=0$。用杯平方独立检查时，$a^2=b^2=0$ 因为它们来自各圆周，而 $(a+b)^2=a^2+2ab+b^2=0$，同一维公式吻合。$ab$ 是二次类，不能调用一维平方公式，不过三次群已经为零，也核对了 $\beta_2(ab)=0$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 环按两因子截断为 $\mathbb F_2[x,y]/(x^4,y^3)$，故
$$
\beta_2(xy)=x^2y+xy^2,\qquad
\beta_2^2(xy)=x^2y^2+x^2y^2=0 .
$$
第一步的两项都还在各自顶次内；第二步使用 $\beta_2(x^2)=\beta_2(y^2)=0$，余下两项相同而模二抵消，并非因超过维数而零。又 $\beta_2(x^3y)=x^4y+x^3y^2=x^3y^2$，其中 $x^4y$ 因第一个因子只有三维而零，最后一项是非零的乘积顶类。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 设 $x\in\widetilde H^1(\mathbb{RP}^2;\mathbb F_2)$ 为生成元。在 $\mathbb{RP}^2$ 上有 $\beta_2 x=x^2\ne0$。约化悬挂可用 $S^1$ 与原空间的砸积实现；悬挂同构等价于与圆周的一次生成元作约化交叉积。该圆周类有整闭提升，故按照（25.3）的交叉积版本，模二连接只能作用在另一因子，得到 $\beta_2(\sigma x)=\sigma(x^2)\ne0$。也可由悬挂相对长正合列和系数长正合列的自然比较得同一关系，可能的交换符号在模二消失。楔空间 $S^2\vee S^3$ 的二次生成元从 $S^2$ 拉回，而 $H^3(S^2;\mathbb F_2)=0$，自然性给它的 $\beta_2=0$，故不可能有同伦等价。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 第 $k+1$ 胞腔的整系数边界是第 $k$ 胞腔的 $m$ 倍；转置后，次数 $k$ 到 $k+1$ 的整余边界也是乘 $m$。因 $m$ 为偶数，模二微分为零，所以这两次各有一个模二生成元。提升第 $k$ 个生成元为一，余边界除以二后取模二，得 $\beta_2(x)=(m/2\bmod2)y$。$m=2$ 时非零，$m=4$ 时为零，但仅看原来的模二胞腔链复形，两个都是零微分下的两个一维项，因此不能区分。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 对 $x^3$，三个可能的正次输出为 $\operatorname{Sq}^1=x^4$、$\operatorname{Sq}^2=x^5$、$\operatorname{Sq}^3=x^6$，因为三个系数 $3,3,1$ 都奇；更高的指标因不稳定性为零。对 $x^4$，$i=1,2,3$ 的系数分别为 $4,6,4$，模二都零，而且 $i=3$ 的输出次数七也已超过顶维。$i=4$ 的系数是一，原本的最高平方是 $x^8$，却因顶维六而截掉。$i>4$ 又由不稳定性为零。故 $x^4$ 的所有正次结果都为零，但原因不尽相同。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 对 $u^2$，将 $u+u^2$ 平方，模二交叉项消失，留下 $u^2+u^4$；所以升二次的 $\operatorname{Sq}^2(u^2)=0$，而升四次的 $\operatorname{Sq}^4(u^2)=u^4\ne0$。对 $u^3$，展开 $(u+u^2)^3=u^3+u^4+u^5+u^6$（中间二项系数三模二为一），在 $\mathbb{CP}^4$ 中截断高于 $u^4$ 的幂，故总平方是 $u^3+u^4$。此时唯一非零的正次部分是 $\operatorname{Sq}^2(u^3)=u^4$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** Cartan 的三项为 $\operatorname{Sq}^2(x^2)u$、$\operatorname{Sq}^1(x^2)\operatorname{Sq}^1(u)$ 和 $x^2\operatorname{Sq}^2(u)$。第一项为 $x^4u$，中项因两个因子的 $\operatorname{Sq}^1$ 都为零而消失，第三项为 $x^2u^2$。故 $\operatorname{Sq}^2(x^2u)=x^4u+x^2u^2$。两项都是六次类，却分别处在 Künneth 分解的双次数 $(4,2)$ 和 $(2,4)$，没有超过各因子的截断，因而线性无关，不能互相抵消。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 记球的低次生成元为 $z$。如果 $f^*z$ 非零，它就等于唯一的非零低次类 $\sigma^s u$。由自然性，
$$
0=f^*(\operatorname{Sq}^2z)=\operatorname{Sq}^2(f^*z)=\sigma^s(u^2).
$$
左边为零是因球面没有高两次的上同调，右边非零是由悬挂同构，矛盾。若 $\Sigma^s\mathbb{CP}^1\cong S^{2+s}$ 的包含有一个收缩，设包含为 $i$、收缩为 $r$，就有 $i^*r^*=\operatorname{id}$，要求 $r^*z$ 非零。这与刚证的任何映射拉回为零冲突。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 悬挂前，$\mathbb{CP}^2$ 的二次类 $u$ 有非零的 $u^2$，而楔和中二次来自 $S^2$，其平方从球面已为零。悬挂后，两个空间的正次数都只有三、五，三次平方应在六次，所以普通杯积都为零。原先四次的 $u^2$ 悬挂为五次，并不是 $\sigma u$ 的新杯平方；它被保存在 $\operatorname{Sq}^2(\sigma u)=\sigma(u^2)$ 中。楔和上的三次生成元从 $S^3$ 拉回，故该运算为零。于是两空间虽然普通环相同，稳定平方仍将它们区分。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**练习 27.1 题解。** 用 (27.2)，$H(b\circ f\circ a)=2^2\cdot(-3)\cdot H(f)=-12$。预合成给从 $X_{f\circ a}$ 到 $X_f$ 的比较映射，顶胞腔的定向生成元拉回乘 $-3$，故负号在这里产生。后合成的比较映射在顶胞腔为恒等，在底球面的生成元拉回乘 $2$；底次类参与杯平方，所以贡献四。即使把 $b$ 换成度 $-2$，平方后的符号也不会抵消 $a$ 的负号。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**练习 27.2 题解。** 用 $a,b$ 表示球面乘积两因子的生成元。单边平方都为零，故 $(a+b)^2=ab+ba=(1+(-1)^n)ab$。由于顶胞腔的拉回送生成元到 $ab$，对 $n=3$ 得到 $H=0$，对 $n=4$ 得到 $H=2$。$n=3$ 的零来自三次类交叉项的符号相消；事实上该维数任意这样的平方在整顶次群中都为零。这个不能分辨附着的读数本身并未给出任何零伦，也不由此断言该个 Whitehead 平方实际上是否零伦。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**练习 27.3 题解。** 若原类为 $[f]$，则 $[f]+3[\iota_n,\iota_n]$ 的不变量为 $-5+3\cdot2=1$，由加法公式及偶维 Whitehead 平方的计算得到。改目标球定向只会把底次生成元变成负，平方不改；等价地，后合成度负一给因子 $(-1)^2=1$。即使反转源球定向使不变量变成 $5$，也不能仅靠定向把绝对值从五变到一。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**练习 27.4 题解。** 胞腔只在 $0,4,8$ 次，故中次群为 $\mathbb Z$ 且流形单连通（没有一胞腔），从而可定向。Poincaré 对偶将 $H^4$ 与 $H_4$ 同构，整系数上同调和同调在这里都无挠；于是中次杯积配对与对基本类求值给出 $\mathbb Z$ 上的完美配对。一维自由模上的完美配对的矩阵只能是 $(1)$ 或 $(-1)$。所以 $\mathbb H P^2$ 的四次生成元平方非零；楔和里的四次生成元从 $S^4$ 拉回，而该球没有八次上同调，平方为零。上同调环不等，尽管分次群同构，也不可能同伦等价。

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
$X_f$ 的正次数只有 $6,12$。第一复合先把六次送到十次，另一个先送到七次，这两群均为零，因此 $\mathrm{Sq}^6\bar x_f=0$。由 (28.1) 可知 $H(f)$ 为偶数。并未由此推出它一定为零，Whitehead 平方在该偶维就给出二。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**练习 28.2 题解。** $12=4\cdot3$，故取 $a=4,b=8$。在 $t=0,1,2$ 时，组合数分别为 $\binom74=35$、$\binom62=15$、$\binom50=1$，都为奇数。因此
$$
\mathrm{Sq}^{12}
=\mathrm{Sq}^4\mathrm{Sq}^8+\mathrm{Sq}^{11}\mathrm{Sq}^1
+\mathrm{Sq}^{10}\mathrm{Sq}^2 .
$$
作用于十二次类时，右侧的第一步分别到二十次、十三次、十四次；而映射锥两项正次数为十二和二十四，所以都为零。于是整 Hopf 不变量能被二整除。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**练习 28.3 题解。** 若 $a+b=16$ 且 $a,b>0$，则 $b-1=15-a$，在四个低位恰是 $a$ 的逐位取补。由 $\mathbb F_2$ 中的二进制乘积分解，要让 $\binom{b-1}{a}$ 为奇数，$a$ 的每个非零位都须同时是 $b-1$ 的非零位。$a$ 非零而两者逐位不交，故不可能；此推论对满足 Adem 适用条件的那些拆分当然也成立。结论只是不能靠这种展开取出系数一的 $\mathrm{Sq}^{16}$，没有构造映射，不能得出存在性。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**练习 28.4 题解。** 两个锥在整系数和模二系数上都只有四、八两个正次生成元。整杯平方分别为 $0$ 与 $2y$，故整上同调环区分它们；模二后两者均平方零，上同调环相同。对四次生成元，正次平方只有 $\mathrm{Sq}^4$ 可能落到非零群，但它就是模二杯平方，两者都零。对八次生成元，一切正次平方超出顶次；对零次的单位，一切正次平方按不稳定性也是零。因此全部这些模二平方在两者间一致，而整数杯积仍能区分有效附着和零附着。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**练习 28.5 题解。** 由最高平方，$\mathrm{Sq}^6(u^3)=(u^3)^2=u^6\ne0$。另一方面，$\mathrm{Sq}^1(u^3)=0$（目标为奇数次），而第 26 章的射影公式给
$$
\mathrm{Sq}^4(u^3)=\binom32 u^5=u^5,\qquad
\mathrm{Sq}^2(u^5)=\binom51u^6=u^6 .
$$
因此 $n=6$ 的 Adem 关系两侧同为 $u^6$。在这里 $u^3$ 的次数为六，但 $H^{10}(\mathbb{CP}^6;\mathbb F_2)$ 并不为零，承载非零的第一步 $u^5$；恰好缺了定理 28.1 所用的映射锥中间次数间隙。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**练习 29.1 解答。** 这里 $d=4,m=2$，令 $x$ 次数 4、$y$ 次数 11，取 $\mathbb Q[x]\otimes\Lambda(y)$，$dx=0$、$dy=x^3$。选顶底四次类的闭代表，三次幂在十二次上同调为零，故有一个十一形式作为原像，给拟同构。代数上该微分把 $y\mathbb Q[x]$ 单射送到 $x^3\mathbb Q[x]$，故只有 $1,x,x^2$ 的上同调类。两个不可分解生成元恰在 4、11 次，所以这两次有理同伦一维，其余 $k\ge2$ 次为零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**练习 29.2 解答。** $S^4$ 的模型取 $|x|=4,|y|=7$，$dx=0$、$dy=x^2$。由于 $dx=0$，Leibniz 公式给 $d(yx)=x^3$，所以上同调类为零；但 $x$ 是自由偶次多项式生成元，其三次方作为代数元素仍非零。七次上同调为零，因为该次唯一项 $y$ 的微分不为零；七次有理同伦则由不可分解生成元 $y$ 读出，是一维。这两个结果发生在同一次数，却由两种不同的操作得到。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**练习 29.3 解答。** 两边的加法上同调都在 $0,2,4,6$ 各一维，其余为零。$\mathbf{CP}^3$ 的模型为次数 $2,7$ 的 $x,y$，$dy=x^4$，所以有理同伦仅在 2、7 次一维。$S^2\times S^4$ 的模型由两球面张量：第一个给 2、3 次，第二个给 4、7 次，四个次数各一维。乘法也能区分：射影空间的非零二次类平方是非零四次类；乘积中任一二次类来自 $S^2$，它的平方为零。这里不是加法群遗漏了一个次数，而是其读数不包含乘法。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**练习 29.4 解答。** 两个奇球面的极小模型各为一个外生成元，乘积模型为 $(\Lambda(u,v),0)$，其中 $|u|=3$、$|v|=5$。顶上同调由非零的乘积 $uv$ 生成，次数 8；但 $uv$ 是可分解的，在不可分解商中为零，所以不会给出八次有理同伦方向。非零有理同伦只有 3、5 次各一维。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**练习 29.5 解答。** 普通上同调环为 $\mathbb Q[u]/(u^2)$，正次不可分解商只剩二次类 $u$。这样误数就漏掉了 $\pi_3(S^2)\otimes\mathbb Q\cong\mathbb Q$。这个环不是一个自由的分次交换代数：唯一的非零正次不可分解生成元是偶次的，而自由偶次生成元的平方不可能被代数关系直接设为零。极小模型必须先让 $x^2$ 存在，随后以三次生成元 $y$ 的微分 $dy=x^2$ 令它成为边界。模型与截断环拟同构可证明形式性，但不可分解商须在极小模型上读。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**练习 30.1 解答。** 将两个 $S^2$ 模型张量，得到 $x_1,x_2$ 两个二次偶生成元和 $y_{11},y_{22}$ 两个三次奇生成元，微分为 $dy_{11}=x_1^2,dy_{22}=x_2^2$，没有四次生成元。二、三、四次有理维数因此为 $2,2,0$；楔和的对应维数是 $2,3,2$。乘积模型中 $x_1x_2$ 闭但不是边界，代表非零的顶类；楔和模型先多了 $y_{12}$ 消掉这条杯积，然后还要用两条 $z_i$ 消掉支路之间的两条五次关系。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**练习 30.2 解答。** 三个二次生成元取 $x_1,x_2,x_3$。为消掉所有二次乘积，添 $y_{ij}$（$i\le j$）六个，微分给六项不同的 $x_i x_j$，所以至四次都无额外上同调。五次项为 $x_k y_{ij}$，共 $3\cdot6=18$ 项。其微分是 $x_kx_ix_j$；每个总指数为三的单项式都可选出任一出现的 $x_k$，剩下的是另一对因子，故像铺满三变量三次单项式的空间，维数为 $\binom{5}{3}=10$。核为八维，且四次没有进入它的边界，因此须添八条四次生成元。按第 30.2 节继续消掉更高次数而不改低次，就得到所求维数 $(3,6,8)$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**练习 30.3 解答。** 前三个生成元给正确的二次、三次和四次上同调：$x,z$ 分别给两个正次类，$x^2$ 为边界，而 $y$ 本身不闭。在五次，只有 $xz,xy$ 两项，$d(xz)=0$、$d(xy)=x^3\ne0$，并且四次没有送入五次的边界。所以要添一个四次生成元 $w$ 令 $dw=xz$。这不会引入新的四次周期，因 $xz$ 的旧类非零；也不添五次元素。目标楔和的上同调在四次以上为零，故后续可按同样的逐层延拓完成，不改这些生成元。二、三、四次有理同伦维数分别是 $1,2,1$；三次的两条方向为 $y,z$，不是只有闭生成元 $z$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**练习 30.4 解答。** 第一回缩把 $[\iota_1,\iota_1]$ 送到 $S^2$ 的恒等类的 Whitehead 平方，把另一条平方和混合积送到零；第二回缩的作用对调。由[第二十七章](27_integer_hopf_invariant_and_whitehead_square.md)，二球面的 Whitehead 平方的 Hopf 不变量绝对值为 2，故有理化非零，张成球面的三次有理方向。于是任何三条积的线性关系经回缩都迫使两条平方的系数为零。剩下的混合积由第 30.3 节的杯积论证具有无限阶，所以它的系数也必须为零。三条独立向量已铺满三维空间，因而是一组有理基。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**练习 30.5 解答。** 六次有四项纯三次多项式，三项 $y_{11}y_{12},y_{11}y_{22},y_{12}y_{22}$，以及四项 $x_i z_j$。前四项均闭，但已经是五次微分的像。其余七项的微分全在由 $x_1\rho_1,x_2\rho_1,x_1\rho_2,x_2\rho_2$ 张成的空间内：对三个 $y$ 乘积，Leibniz 逐个给
$$
d(y_{11}y_{12})=-x_1\rho_1,\quad
d(y_{11}y_{22})=-x_2\rho_1-x_1\rho_2,\quad
d(y_{12}y_{22})=-x_2\rho_2.
$$
四个 $x_i z_j$ 的像恰是所列四项；它们独立，因为前两项的 $y_{11}$ 系数分别含 $x_1x_2,x_2^2$，后两项的 $y_{22}$ 系数分别含 $-x_1^2,-x_1x_2$。故其余七项上的微分秩为 4，核为 3。一组周期代表是
$$
y_{11}y_{12}+x_1z_1,\qquad
y_{11}y_{22}+x_2z_1+x_1z_2,\qquad
y_{12}y_{22}+x_2z_2 .
$$
它们各自带不同的 $y$ 乘积，五次边界只给纯多项式，故确实为三个不同的上同调方向。下一步须添三条五次生成元令它们为边界；没有现有五次生成元，且后续不改较低次数。因此 $\dim_{\mathbb Q}\pi_5(X)_{\mathbb Q}=3$。

</div>

## 第三十一章

[返回章末习题](31_thom_class_euler_class_and_integral_gysin_sequence.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 任取一个非零常向量，得到一条处处非零的截面，所以 $e=0$。记 $v$ 为从 $S^{r-1}$ 拉回的定向生成元。由对基点的自然性，$q_!v$ 限制到任一基点均为 $1$，所以 $q_!v=1\in H^0(B;R)$。相应短正合列是
$$
0\to H^k(B;R)\xrightarrow{q^*}H^k(B\times S^{r-1};R)
\xrightarrow{q_!}H^{k-r+1}(B;R)\to0.
$$
映射 $b\mapsto q^*b\smile v$ 是右分裂，因为 $q_!(q^*b\smile v)=b$。而 $v^2$ 是球面上超维的杯积拉回，故为零。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 每条纤维的正生成元改为它的负元，由唯一性 $U$ 改成 $-U$，故 $\Phi$ 也改成 $-\Phi$，$e=s^*j(U)$ 改成 $-e$。球面和圆盘对未改变，连接箭头 $\delta$ 不变，而 $\Phi^{-1}$ 改成 $-\Phi^{-1}$，所以 $q_!$ 改成 $-q_!$。$q^*$ 保持原样；任何同态乘以 $-1$ 都不改像和核，因此各处正合性不受影响。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 底空间环有 $a^2=b^2=0$，而 $ab$ 生成四次。Euler 乘法在零次把 $1$ 送到 $a+b$，是单射；在二次把 $u a+v b$ 送到 $(u+v)ab$，是满射，核由 $a-b$ 生成。故总空间零次为 $\mathbb Z$，一次为零，二次为 $\mathbb Z\langle q^*a\rangle$（商去 $a+b$），三次经 $q_!$ 同构到 $\mathbb Z\langle a-b\rangle$，四次为零，五次经 $q_!$ 同构到 $\mathbb Z\langle ab\rangle$，其余为零。取 $c\in H^3(S(E);\mathbb Z)$ 满足 $q_!c=a-b$，则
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

**解。** 若 $k<r-1$，Gysin 列中夹着 $q^*$ 的两组底空间次数 $k-r$、$k-r+1$ 均负，故它是同构。在 $k=r-1$，$q_!$ 的像为 $H^0(B;\mathbb Z)=\mathbb Z$ 中乘 $e$ 的核。由 $q_!$ 的自然性，这个整数恰是总空间类在各定向纤维的限制系数；反过来像中的每个整数确实由总空间某类得到。若 $e$ 的阶为 $N$，核为 $N\mathbb Z$；若无限阶则核为零，仅零类可由限制得到。

</div>

## 第三十二章

[返回章末习题](32_lens_spaces_cohomology_and_bockstein_multiplication.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解。** 这里 $m=2$、$N=5$。偶次 $2,4$ 分别由 $a,a^2$ 生成 $\mathbb Z/5$，零次与五次为 $\mathbb Z$，一次、三次及更高次为零。底的 $x^2$ 在四次生成 $\mathbb Z$，经 Gysin 余核降为模五生成元，故 $a^2=q^*(x^2)\ne0$。$a^3$ 位于六次而为零，也可由 $x^3=0$ 看出。取五次生成元 $w$，全部关系为 $5a=0$、$a^3=0$、$aw=0$、$w^2=0$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解。** 两者在零到三次各有一维。对于 $N=6$，不论把循环生成元送到模四的 $1$ 或 $3$，其六倍均是 $2\bmod4$，不能提升。故一次生成元 $\eta$ 的平方是二次生成元，环为 $\mathbb F_2[\eta]/(\eta^4)$。对于 $N=12$，将循环生成元送到 $1\bmod4$ 可以提升，故 $\eta^2=0$，环为 $\mathbb F_2[\bar a,\eta]/(\bar a^2,\eta^2)$。两者的 $\bar a\eta$ 都是顶次生成元，但唯一非零一次类的平方不同，因而不是同一个分次环。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解。** $\mu_2=\{1,-1\}$ 在实坐标上是对径作用，故 $L_2^{2m+1}$ 就是 $\mathbb{RP}^{2m+1}$。因 $2\equiv2\bmod4$，有 $\bar a=\eta^2$，把它代入 $\bar a^{m+1}=0$ 得 $\eta^{2m+2}=0$，从而环是 $\mathbb F_2[\eta]/(\eta^{2m+2})$。最高非零幂 $\eta^{2m+1}=\bar a^m\eta$，由 Gysin 的奇次同构确为生成元。截断指数正好比流形维数多一。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解。** 每个 $\mu_M$ 轨道分成 $[\mu_M:\mu_N]=M/N$ 个 $\mu_N$ 轨道。有限群自由作用给局部互不重叠的提升；复坐标乘单位标量保实定向，两个商的定向可从同一个球面降下，因此每片提升均保向。记覆盖为 $f$，两边的射影投影满足 $q_M f=q_N$，所以 $f^*(a_M)=q_N^*x=a_N$。覆盖的局部度均为 $+1$，故 $f_*[L_N]=(M/N)[L_M]$。若 $w_M,w_N$ 均在相应定向基本类上取值 $1$，配对给 $f^*w_M=(M/N)w_N$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解。** 若 $\ell\nmid N$，在 $\mathbb F_\ell$ 中乘 $N$ 可逆，Gysin 列消去内部各次，仅零次、顶次为 $\mathbb F_\ell$；乘法就是奇维球面的环，顶类平方为零。若 $\ell\mid N$，Euler 类为零，各偶次类为 $\bar a^i$，其中 $\bar a$ 是二次拉回类；取 $q_!\eta=1$，各奇次类为 $\bar a^i\eta$，范围皆为 $0\le i\le m$。分次交换律给 $2\eta^2=0$，而 $2$ 可逆，故 $\eta^2=0$。所以环为
$$
\mathbb F_\ell[\bar a]/(\bar a^{m+1})\otimes_{\mathbb F_\ell}\Lambda_{\mathbb F_\ell}(\eta).
$$
列举的两族基元证明没有其他关系。模二时这条分次交换律不强制平方为零，才需要额外的模四提升检验。

</div>
