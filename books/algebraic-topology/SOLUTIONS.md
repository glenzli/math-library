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
