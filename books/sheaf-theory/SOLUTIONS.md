# 习题解答

## 第一章解答

[返回第一章练习](01_presheaves_and_gluing.md#练习)

<div data-mb-solution="sh-answer-1-1" data-mb-for="sh-1-1">

**解答 1.1.** 在交叠 $(0,1)$ 上，$|x|=x$、$|x-1|=1-x$，故 $f_U(x)=f_V(x)=x$。两条公式连续，命题 1.4 给出唯一粘合。分段写为

$$
f(x)=
\begin{cases}
0,& -2<x\leq 0,\\
x,& 0<x\leq 1,\\
2x-1,& 1<x<2.
\end{cases}
$$

换成 $f_V+1$ 后，在 $(0,1)$ 上两条公式分别为 $x$ 与 $x+1$，所以该族在这里失去匹配条件。

</div>

<div data-mb-solution="sh-answer-1-2" data-mb-for="sh-1-2">

**解答 1.2.** 若 $U\ne\varnothing$，覆盖的指标集 $I$ 必非空。所有限制皆为 $\operatorname{id}_A$，即使交叠为空，匹配条件也要求 $s_i=s_j$ 对全部 $i,j$ 成立。因此匹配族由一个共同取值 $a\in A$ 给出，唯一粘合就是 $a$。空覆盖只含一个空匹配族，其任一粘合须属于 $P_A(\varnothing)=\{0,1\}$，且没有限制等式可检验，所以 $0$ 与 $1$ 都是粘合。

</div>

<div data-mb-solution="sh-answer-1-3" data-mb-for="sh-1-3">

**解答 1.3.** 每个含 $b$ 的开集都含 $a$，故局部常值函数必须有 $f(b)=f(a)$。给定 $u,v\in A$，令 $f(a)=f(b)=u$、$f(c)=v$ 就得到局部常值函数，因为开集 $\{a,b\}$ 与 $\{c\}$ 分别给出恒定的局部表达。因此求值 $f\mapsto(f(a),f(c))$ 将 $\underline A(X)$ 双射到 $A^2$。开子空间 $\{a,c\}$ 为离散空间，其截面用同样的顺序也识别为 $A^2$。限制映射在这两个识别下是恒等。

</div>

<div data-mb-solution="sh-answer-1-4" data-mb-for="sh-1-4">

**解答 1.4.** 恒等与复合规则逐分量成立，所以 $H$ 是预层。设 $((s_i,t_i))_i$ 是一个 $H$ 的匹配族。按积中的相等定义，$(s_i)_i$ 在 $F$ 中匹配，$(t_i)_i$ 在 $G$ 中匹配。令 $s,t$ 为它们的唯一粘合，则 $(s,t)$ 是 $H$ 中的粘合。任何其他粘合的两个分量都须分别粘合这两个族，故为相同的 $(s,t)$。对空覆盖，两个分量各只有一个可能值，证明依旧成立。逐开集定义两个投影

$$
(s,t)\longmapsto s,\qquad (s,t)\longmapsto t .
$$

它们与逐分量的限制相容，所以给出预层态射，也就是这里的层态射。

</div>

<div data-mb-solution="sh-answer-1-5" data-mb-for="sh-1-5">

**解答 1.5.** 有界连续函数的限制仍有界且连续。恒等与复合规则继承自函数限制。若两个 $B(U)$ 的截面在一个覆盖的每个成员上相同，则任意 $x\in U$ 都能在某个成员上检验它们的取值，所以二者逐点相同。空开集上的空函数也唯一，故 $B$ 分离。

对每个 $n$，$|x|<n$ 说明恒等函数在 $U_n$ 上有界。在 $U_n\cap U_m$ 上两份截面都取值 $x$，因此匹配。任何粘合在每个实数 $x$ 处都得取值 $x$，而恒等函数在整个 $\mathbb R$ 上无界。这族截面在连续函数层中有粘合，在 $B$ 中没有粘合。

</div>

## 第二章解答

[返回第二章练习](02_stalks_and_etale_spaces.md#练习)

<div data-mb-solution="sh-answer-2-1" data-mb-for="sh-2-1">

**解答 2.1.** 若 $s_x$ 由 $s\in F(U)$ 代表，则 $N_x\subseteq U$ 且 $s|_{N_x}$ 代表同一芽，故给定的映射满射。若 $s,t\in F(N_x)$ 代表同一个芽，则它们在某个 $x\in W\subseteq N_x$ 上相同。最小性给出 $N_x\subseteq W$，所以 $W=N_x$，并由此得 $s=t$。在所给的两点空间中，$a$ 的最小开邻域是 $X$，$b$ 的最小开邻域是 $\{b\}$，故 $F_a$ 与 $F(X)$ 双射，$F_b$ 与 $F(\{b\})$ 双射。

</div>

<div data-mb-solution="sh-answer-2-2" data-mb-for="sh-2-2">

**解答 2.2.** 若 $\alpha_U(s)=\beta_U(s)$，将两侧限制到 $V\subseteq U$ 并用态射的相容性，得 $\alpha_V(s|_V)=\beta_V(s|_V)$。所以限制可定义在 $K$ 上。对覆盖 $(U_i)_i$ 上的一族匹配截面 $s_i\in K(U_i)$，先在 $F$ 中粘成唯一的 $s\in F(U)$。$\alpha_U(s)$ 和 $\beta_U(s)$ 在每个 $U_i$ 上相同，由 $G$ 的分离性知二者相同，所以 $s\in K(U)$。粘合的唯一性来自 $F$。故 $K$ 为层。

$K_x\to F_x$ 的像落在两个茎上映射取同值的子集中。若两个 $K$ 截面的芽在 $F_x$ 中相同，代表截面在某个共同邻域中作为 $F$ 的截面相同。限制保持 $K$，且 $K$ 中的相等就是相应 $F$ 元素的相等，故两个芽在 $K_x$ 中相同，给出单射。反过来，取 $a=s_x\in F_x$ 满足 $\alpha_x(a)=\beta_x(a)$，其中 $s\in F(U)$。由芽相等的定义，在某个含 $x$ 的开集 $V\subseteq U$ 上有

$$
\alpha_V(s|_V)=\alpha_U(s)|_V=\beta_U(s)|_V=\beta_V(s|_V).
$$

于是 $s|_V\in K(V)$，其芽映到 $a$，所以像恰是所求子集。

</div>

<div data-mb-solution="sh-answer-2-3" data-mb-for="sh-2-3">

**解答 2.3.** 第 2.1 节的求值计算说明，对每个 $x$，$\underline A_x\to A$、$s_x\mapsto s(x)$ 是双射，因此 $(x,s_x)\mapsto(x,s(x))$ 给出底集的双射，并保持到 $X$ 的投影。

每个乘积基开集 $U\times\{a\}$ 恰对应恒为 $a$ 的截面所给的基开集。反向，若 $s:U\to A_{\mathrm{disc}}$ 是局部常值截面，则 $\widehat s(U)$ 的像是

$$
\bigcup_{a\in A}s^{-1}(\{a\})\times\{a\}.
$$

每个 $s^{-1}(\{a\})$ 在 $U$ 中开，因而也在 $X$ 中开。该像是积拓扑中的开集。两边的基开集沿此双射都得到开集，故它是同胚。

</div>

<div data-mb-solution="sh-answer-2-4" data-mb-for="sh-2-4">

**解答 2.4.** 若 $x\in W$，有开集 $V$ 满足 $x\in V\subseteq U$ 且 $s|_V=t|_V$。每个 $y\in V$ 都有 $s_y=t_y$，故 $V\subseteq W$。这样的 $V$ 覆盖 $W$，所以 $W$ 开。$s|_W,t|_W$ 在此覆盖上相同，由分离性有 $s|_W=t|_W$。若开集 $W'\subseteq U$ 上两个限制相等，则 $W'$ 每点的芽相等，因而 $W'\subseteq W$，得到所求最大性。

在实数例子中，两个函数在 $0$ 以外取值不同，并在 $0$ 的每个开邻域内于某个非零点取值不同。由此 $0$ 处的芽也不同，所以 $W=\varnothing$。

</div>

<div data-mb-solution="sh-answer-2-5" data-mb-for="sh-2-5">

**解答 2.5.** 映射 $r$ 是第一投影与 $p$ 的复合，所以连续。取 $(e,d)\in E\times_XD$。选 $e,d$ 的局部同胚邻域 $N,M$，分别投到开集 $V,W$。集合 $(N\times M)\cap(E\times_XD)$ 在纤维积中开，且 $r$ 把它映到 $V\cap W$。逆映射为

$$
x\longmapsto \bigl((p|_N)^{-1}(x),(q|_M)^{-1}(x)\bigr),\qquad x\in V\cap W .
$$

两分量连续，所得映射连续到积空间，且像落在该开子空间，故它也是到该开子空间的连续映射。该公式确为逆，所以 $r$ 是局部同胚。

对开集 $U$，$\Gamma_r(U)$ 的连续截面与两个投影复合，得到 $\Gamma_p(U)$ 和 $\Gamma_q(U)$ 中各一个截面。反过来，给定这样的两个截面 $\sigma,\tau$，配对映射 $x\mapsto(\sigma(x),\tau(x))$ 连续且两分量投到同一个 $x$，所以给出 $r$ 的连续截面。两种操作互逆，且都与限制到开子集相容，得到自然双射。

</div>

## 第三章解答

[返回第三章练习](03_sheafification_and_abelian_sheaves.md#练习)

<div data-mb-solution="sh-answer-3-1" data-mb-for="sh-3-1">

**解答 3.1.** 每个连续函数在一点附近有界，因为可把邻域缩到该点的函数值上下相差不到 $1$。因此有界连续函数预层到连续函数层的包含在茎上满射。若两个有界函数在连续函数层中代表同一个芽，则它们在一个共同邻域内相同，作为有界函数的限制也相同，故在茎上单射。该包含经层化后仍在茎上双射，由定理 2.4 得到层同构。全局函数 $t\mapsto t$ 在 $(-n,n)$ 上的限制有界，且在所有交叠上相同，这些局部代表给出它的全局截面。

</div>

<div data-mb-solution="sh-answer-3-2" data-mb-for="sh-3-2">

**解答 3.2.** 离散空间的每个点有最小开邻域 $\{x\}$，故取单点上的截面就是取茎。任一开集都是其中各单点的不交并，层条件把其截面识别为单点取值之积。满态射在每个茎上满射，所以在这至多两个因子的积上满射。空开集的截面是零群，也满足结论。

</div>

<div data-mb-solution="sh-answer-3-3" data-mb-for="sh-3-3">

**解答 3.3.** 有 $t^2f=t(tf)$，故乘以 $t^2$ 的像包含在乘以 $t$ 的像内。函数 $t$ 的芽由 $t\cdot1$ 得到。若也是 $t^2f$，则在某个去心邻域中 $f(t)=1/t$，无法在原点连续延拓，所以该芽不属于较小的像茎。

</div>

## 第四章解答

[返回第四章练习](04_direct_and_inverse_images.md#练习)

<div data-mb-solution="sh-answer-4-1" data-mb-for="sh-4-1">

**解答 4.1.** 对 $Z$ 上的开集 $W$，集合等式 $(g\circ f)^{-1}(W)=f^{-1}(g^{-1}(W))$ 使直接像的取值及限制一致。逆像通过拉回局部同胚构造。若 $E\to Z$ 是原芽空间，则 $(x,(y,e))\mapsto(x,e)$ 把 $X\times_Y(Y\times_ZE)$ 同胚到 $X\times_ZE$，逆映射为 $(x,e)\mapsto(x,(f(x),e))$。两者与到 $X$ 的投影相容，故其截面层同构。

</div>

<div data-mb-solution="sh-answer-4-2" data-mb-for="sh-4-2">

**解答 4.2.** $0$ 的任意小区间与 $U$ 的交是一个非空连通区间，所以直接像的茎为 $\mathbb Z$。零延拓的 $0$ 茎为零。全实直线上的零延拓截面须在 $(0,\infty)$ 上局部常值，并在靠近零处取零。该半直线连通，故截面处处为零，得到 $(j_!F)(\mathbb R)=0$。

</div>

<div data-mb-solution="sh-answer-4-3" data-mb-for="sh-4-3">

**解答 4.3.** $i_*K(X)=A$，$i_*K(\{b\})=i_*K(\varnothing)=0$。非恒等限制均为到零群的映射。$a$ 的最小开邻域是 $X$，故 $a$ 茎为 $A$。$b$ 的最小开邻域是 $\{b\}$，故 $b$ 茎为零。

</div>

## 第五章解答

[返回第五章练习](05_ringed_spaces_tensor_and_line_bundles.md#练习)

<div data-mb-solution="sh-answer-5-1" data-mb-for="sh-5-1">

**解答 5.1.** 在任何开集上，$a\otimes m\mapsto am$ 是从原张量预层到 $\mathcal M$ 的自然映射，逐开集的逆为 $m\mapsto1\otimes m$。两种复合为恒等，因为 $a\otimes m=1\otimes am$ 是配平关系。故该张量预层已是层，层化仍与 $\mathcal M$ 同构。

</div>

<div data-mb-solution="sh-answer-5-2" data-mb-for="sh-5-2">

**解答 5.2.** 由 $e_j'=h_je_j=h_jg_{ij}h_i^{-1}e_i'$ 得 $g'_{ij}=h_jg_{ij}h_i^{-1}$。若有全局基 $e$，写 $e|_{U_i}=h_ie_i$，各 $h_i$ 为单位，换基后所有转移函数为 $1$。反过来若 $g'_{ij}=1$，各 $e_i'$ 在交上相等，粘出全局截面 $e$。映射 $\mathcal O_X\to\mathcal L$、$a\mapsto ae$ 在每个 $U_i$ 上为同构，故逐茎为同构，$e$ 为全局基。

</div>

<div data-mb-solution="sh-answer-5-3" data-mb-for="sh-5-3">

**解答 5.3.** 局部基为 $e_U\otimes e_U$ 和 $e_V\otimes e_V$，在交叠上后一份等于 $g_{UV}^2(e_U\otimes e_U)$。上弧与下弧分别有 $g_{UV}^2=1$，故这两个局部基粘成全局基，张量平方为自由秩一层。

</div>

## 第六章解答

[返回第六章练习](06_global_sections_and_derived_sections.md#练习)

<div data-mb-solution="sh-answer-6-1" data-mb-for="sh-6-1">

**解答 6.1.** 内射层 $I$ 的分解可取 $I^0=I$、$I^j=0$ 对 $j>0$，所以正次上同调为零。离散空间上，任意开集由不交单点覆盖，$F(X)=\prod_{x\in X}F_x$。对短正合列取全局截面，就是群的逐茎短正合列取积。取积正合，因为满射可逐分量取原像。故施于内射分解后，截面复形在正次数正合，所有正次上同调为零。

</div>

<div data-mb-solution="sh-answer-6-2" data-mb-for="sh-6-2">

**解答 6.2.** 在圆值函数的乘法群中，$z\mapsto z^m$ 是恒等截面的 $m$ 倍。连接映射是群同态，故其类也是相同倍数。若存在连续提升 $h$，函数 $h(e^{2\pi i t})-mt$ 在 $[0,1]$ 上连续且整数值，必为常数。端点差却为 $-m$。所以 $m\ne0$ 时该类非零。$m=0$ 时恒等于 $1$ 的截面有零函数提升，连接类为零。

</div>

<div data-mb-solution="sh-answer-6-3" data-mb-for="sh-6-3">

**解答 6.3.** 给 $V$ 上单态射 $F\hookrightarrow G$ 和态射 $F\to I|_V$。零延拓正合，所以 $j_!F\hookrightarrow j_!G$ 是 $X$ 上的单态射。由 $j_!\dashv j^{-1}$，原态射对应 $j_!F\to I$。用内射性延拓到 $j_!G$，再经同一伴随得到 $G\to I|_V$ 的延拓。因此 $I|_V$ 内射，取只在零次放置 $I|_V$ 的内射分解，即得所求消失。

</div>

## 第七章解答

[返回第七章练习](07_acyclic_resolutions.md#练习)

<div data-mb-solution="sh-answer-7-1" data-mb-for="sh-7-1">

**解答 7.1.** 若 $V\subseteq U$，积层在 $V$ 上的截面是各因子的截面族。在各因子中分别延拓至 $U$，得到积层中的延拓。限制到开集后，要检验的每一对开集及限制本来就是原空间中的一对开集及限制，所以满射性仍成立。对直和项 $A$，设有纳入 $A\to B$ 与收缩 $B\to A$，复合为恒等且 $B$ 松弛。将 $A(V)$ 的元素先经纳入后在 $B(U)$ 中延拓，再经收缩，即得 $A(U)$ 中原截面的延拓。

</div>

<div data-mb-solution="sh-answer-7-2" data-mb-for="sh-7-2">

**解答 7.2.** 任一点的 $\underline{\mathbb Z}$-茎均为 $\mathbb Z$，故 $D(\underline{\mathbb Z})(X)=\mathbb Z^2$、$D(\underline{\mathbb Z})(\{b\})=\mathbb Z$，限制为第二投影。原层在 $X$ 上的截面是两个点取同值的函数，在 $\{b\}$ 上任取一个整数，所以嵌入分别为对角嵌入和恒等。商预层的取值为 $\mathbb Z^2/\Delta\mathbb Z\cong\mathbb Z$ 和 $0$。$X$、$\{b\}$ 的任何覆盖都须包含自身，而空开集的商取值为零，所以此商已是层，正是 $Q$。

</div>

<div data-mb-solution="sh-answer-7-3" data-mb-for="sh-7-3">

**解答 7.3.** 设 $\phi:\mathcal M\to\mathcal N$ 是给定模层态射，$t\in\mathcal N(X)$，且在 $U_i$ 上有提升 $s_i$。取从属于覆盖的单位分解 $\rho_i$。在 $U_i$ 上取 $\rho_i s_i$，在 $X\setminus\operatorname{supp}\rho_i$ 上取零。两者在交上相同，粘成 $\widetilde s_i\in\mathcal M(X)$。令 $s=\sum_i\widetilde s_i$，此处覆盖有限，和是有限和。线性给出

$$
\phi(s)=\sum_i\rho_i\,t=\Bigl(\sum_i\rho_i\Bigr)t=t.
$$

</div>

## 第八章解答

[返回第八章练习](08_cech_complexes_and_comparison.md#练习)

<div data-mb-solution="sh-answer-8-1" data-mb-for="sh-8-1">

**解答 8.1.** 复形为

$$
0\longrightarrow F(U)
\longrightarrow F(V)\oplus F(W)
\xrightarrow{(s,t)\mapsto t|_{V\cap W}-s|_{V\cap W}}F(V\cap W)
\longrightarrow0.
$$

第一箭头逐项限制。松弛时任意 $r\in F(V\cap W)$ 可延拓为 $t\in F(W)$，取 $(0,t)$ 即映为 $r$。其余位置的正合性由唯一粘合给出。

</div>

<div data-mb-solution="sh-answer-8-2" data-mb-for="sh-8-2">

**解答 8.2.** 两个开弧及其交分别同胚于实直线的开子集，命题 7.6 对任意阿贝尔群 $A$ 都成立，故覆盖无环。Čech 复形为 $A^2\to A^2$、$(a,b)\mapsto(b-a,b-a)$。核是对角 $A$。除以像中的对角 $A$，可由 $(u,v)\mapsto u-v$ 识别余核为 $A$。因此 $H^0$ 与 $H^1$ 都同构于 $A$，所有更高次均为零。

</div>

<div data-mb-solution="sh-answer-8-3" data-mb-for="sh-8-3">

**解答 8.3.** 原差按上弧、下弧的顺序为 $(0,1)$。新差为 $(b-a,1+b-a)$，两者之差是 $(a,b)$ 的 Čech 边界。取余核识别 $(u,v)\mapsto u-v$ 后，新类仍取值 $-1$。

</div>

## 第九章解答

[返回第九章练习](09_derived_pushforward_and_leray.md#练习)

<div data-mb-solution="sh-answer-9-1" data-mb-for="sh-9-1">

**解答 9.1.** 单点空间的取全局截面是到阿贝尔群范畴的等价，故正次上同调为零，$E_2$ 只保留 $p=0$ 一列。因为 $f_*$ 在单点上的值就是 $X$ 上的截面，$E_2^{0,q}=(R^q f_*F)(*)=H^q(X,F)$。比较到该列的边缘映射在这些识别下为恒等。

</div>

<div data-mb-solution="sh-answer-9-2" data-mb-for="sh-9-2">

**解答 9.2.** 闭嵌入的直接像在 $Z$ 中的茎为原茎，在补集上的茎为零，所以正合。对内射分解应用 $i_*$ 仍在正次数正合，得到 $R^q i_*F=0$。Leray 只余 $q=0$ 行，给出 $H^n(Z,F)\cong H^n(X,i_*F)$，也可由取内射分解时两者的截面复形相同直接得到。

</div>

<div data-mb-solution="sh-answer-9-3" data-mb-for="sh-9-3">

**解答 9.3.** 三个平凡开片的直接像是 $\underline{A^3}$。推前正合，故计算底空间上的这一层即可。由练习 8.2，$H^0$ 与 $H^1$ 各为 $A^3$，次数 $n\ge2$ 为零。各分量来自某一张上的同一个圆周计算。

</div>

<div data-mb-solution="sh-answer-9-4" data-mb-for="sh-9-4">

**解答 9.4.** 两个开集分别有最小点 $a,b$，该开集本身就是最小点在其中的最小开邻域。取整个开集的截面因此等于取该点的茎，是正合函子。两者的交 $\{c,d\}$ 为离散二点集，取截面是取两个茎的积，也正合。故这是无环覆盖。每块上的局部常值截面在包含最小点的开邻域中恒定，所以在该块上只有一个值。交集上则有两个独立值。Čech 微分为 $A\oplus A\to A^2$，把 $(u,v)$ 送到 $(v-u,v-u)$。余核由 $(s,t)\mapsto t-s$ 识别为 $A$，更高次 Čech 项为零。因为 $o$ 在 $Y$ 中唯一的开邻域就是 $Y$，命题 9.1 把对应各茎直接识别为 $H^q(X,\underline A)$。实际纤维 $j^{-1}(o)$ 为空。

</div>

<div data-mb-solution="sh-answer-9-5" data-mb-for="sh-9-5">

**解答 9.5.** 每个开弧上的系数层是常值整数层，交集由两个常值开弧组成。由命题 7.6，这是无环覆盖。用 $U$ 上的基写交叠处的值，Čech 微分为 $(a,b)\mapsto(b-a,-b-a)$。其核为零，因为 $b=a$ 和 $-b=a$ 迫使 $2a=0$。其像由两个分量同奇偶的整数组成，因为 $b=(s-t)/2$ 和 $a=-(s+t)/2$ 解出任意这样的目标对 $(s,t)$。所以余核是 $\mathbb Z/2$，由 $(s,t)\mapsto s+t\bmod 2$ 给出。故 $H^1(Y,L)=\mathbb Z/2$，其余非负次数均为零。有限张覆盖的直接像正合，且 $f_*\underline{\mathbb Z}=\underline{\mathbb Z}^2$。投影公式给出 $f_* f^{-1}L\cong L^{\oplus2}$，再由 Leray 得 $H^n(X,f^{-1}L)\cong H^n(Y,L)^{\oplus2}$，所以只在一次非零，值为 $(\mathbb Z/2)^2$。

</div>

## 第十章解答

[返回第十章练习](10_affines_and_projective_line.md#练习)

<div data-mb-solution="sh-answer-10-1" data-mb-for="sh-10-1">

**解答 10.1.** 复形为

$$
0\longrightarrow\mathbb Z\longrightarrow
\mathbb Z[1/2]\oplus\mathbb Z[1/3]
\xrightarrow{(a,b)\mapsto b-a}\mathbb Z[1/6]\longrightarrow0 .
$$

第一箭头是对角嵌入。若两个分式同值，约分后其分母整除某个 $2$ 的幂与某个 $3$ 的幂，故分母为 $1$，这证明中项正合。对 $r/(2^s3^t)$，取整数 $x,y$ 使 $x2^s+y3^t=1$，则

$$
\frac{r}{2^s3^t}=\frac{rx}{3^t}+\frac{ry}{2^s}.
$$

取 $a=-ry/2^s$ 与 $b=rx/3^t$ 即给出原像。

</div>

<div data-mb-solution="sh-answer-10-2" data-mb-for="sh-10-2">

**解答 10.2.** 两个指数 $m=-1,-3$ 都没有 $0\le j\le m$ 的整数，所以零次皆为零。对 $-1$，条件 $-1<j<0$ 无解，一次也为零。对 $-3$，遗漏的指数为 $-2,-1$，一次上同调以 $t^{-2},t^{-1}$ 两个类为基。

</div>

<div data-mb-solution="sh-answer-10-3" data-mb-for="sh-10-3">

**解答 10.3.** 泛点对应 $(0)$，局部化使 $n$ 成为单位，因此茎为零。若 $p\nmid n$，闭点 $(p)$ 的局部化也使 $n$ 成为单位，仍为零。若 $n=p^e m$ 且 $p\nmid m$，则 $m$ 在 $\mathbb Z_{(p)}$ 中是单位，茎为 $\mathbb Z_{(p)}/p^e\mathbb Z_{(p)}$。分母都与 $p^e$ 互素，因而在模 $p^e$ 意义下可逆，所以该群同构于 $\mathbb Z/p^e\mathbb Z$。

</div>

## 第十一章解答

[返回第十一章练习](11_grothendieck_sites.md#练习)

<div data-mb-solution="sh-answer-11-1" data-mb-for="sh-11-1">

**解答 11.1.** 对两个覆盖筛 $R,S$，任取 $f\in R$，其沿 $f$ 的交的拉回为 $f^*(R\cap S)=f^*S$，因为 $f^*R$ 最大。这个拉回覆盖，所以局部传递给出 $R\cap S$ 覆盖。有限多个的断言由反复取交得到，空交是最大筛，由第一公理覆盖。

</div>

<div data-mb-solution="sh-answer-11-2" data-mb-for="sh-11-2">

**解答 11.2.** 空集上的空筛覆盖，任意两份代表限制到空筛以后相同，故 $P^+(\varnothing)$ 为单点集。$X$ 上最小覆盖筛由两个单点的包含生成，还含空集箭头。它的匹配族给两个单点各取一个 $A$ 中的值，却因限制到空集均为恒等而要求两值相同。因此 $P^+(X)\cong A$。每个单点上的唯一覆盖筛是最大筛，故 $P^+$ 在单点上仍取 $A$。再做一次 plus 时，两个值在空集仅须同为唯一元素，可独立选取，得到 $P^{++}(X)\cong A^2$。

</div>

<div data-mb-solution="sh-answer-11-3" data-mb-for="sh-11-3">

**解答 11.3.** 恒等箭头不经任何一个指定开集分解，因为 $D(2)$ 缺点 $(2)$，$D(3)$ 缺点 $(3)$。交集为 $D(6)$，其取值为 $\mathbb Z[1/6]$。一份匹配族是 $a\in\mathbb Z[1/2]$ 和 $b\in\mathbb Z[1/3]$，二者在 $\mathbb Z[1/6]$ 中相等。练习 10.1 的等化子计算给出唯一的整数粘合。

</div>

## 第十二章解答

[返回第十二章练习](12_descent_and_comparison.md#练习)

<div data-mb-solution="sh-answer-12-1" data-mb-for="sh-12-1">

**解答 12.1.** 第 $2$ 层是 $(n+1)=3$ 个同纤维坐标。$0$ 的纤维有两点，提供 $2^3=8$ 个三元组。$1$ 的纤维只有 $c$，另提供一个。故共九个元素。对 $(a,b,a)$，从第一个、第二个、第三个位置依次删掉一个坐标，分别得到 $(b,a)$、$(a,a)$、$(a,b)$。

</div>

<div data-mb-solution="sh-answer-12-2" data-mb-for="sh-12-2">

**解答 12.2.** 一个连续映射 $h$ 须满足 $h(0,y)=h(1,y)$ 对任意 $y$ 成立，以及 $h(x,0)=h(x,1)$ 对任意 $x$ 成立。这两类识别生成商的等价关系，角点的相等也由它们推出，所以条件充分。商拓扑保证下降映射连续。对给出的函数，因 $\cos(0)=\cos(2\pi)=1$，两条等式均成立。

</div>

<div data-mb-solution="sh-answer-12-3" data-mb-for="sh-12-3">

**解答 12.3.** 每个基对象到 $U$ 的箭头是某个单点 $\{x\}\subseteq U$ 的包含，或空集的包含。给每个 $x\in U$ 独立选取一个 $\{x\}$ 上的截面即可，因为限制到空集只有一个可能值。延拓公式给出 $F(U)=\prod_{x\in U}F(\{x\})$，限制到较小开集时保留对应坐标。

</div>

<div data-mb-solution="sh-answer-12-4" data-mb-for="sh-12-4">

**解答 12.4.** 在单点上，两层的截面都由一个实数决定，映射是恒等。设 $[0,1]$ 上的恒等函数能在有限覆盖 $(T_i\to[0,1])_i$ 的每个成员上提升。每个 $T_i$ 紧，从它到离散实数群的连续映射只有有限的像，所以每个 $T_i\to[0,1]$ 也只能有有限的像。有限多个这样的像无法覆盖区间。故恒等函数没有局部提升，这个层态射不是满态射。

</div>

## 第十三章解答

[返回第十三章练习](13_geometric_morphisms_and_space_valued_descent.md#练习)

<div data-mb-solution="sh-answer-13-1" data-mb-for="sh-13-1">

**解答 13.1.** 逆像把集合 $A$ 送到 $\underline A$，直接像把层 $F$ 送到 $F(X)$。给定函数 $A\to F(X)$ 和局部常值截面 $s:U\to A$，在每个开纤维 $s^{-1}(a)$ 上取 $a$ 所对应全局截面的限制。不同纤维交叠为空，故可唯一粘合。此公式与限制相容，给出所求层态射。

</div>

<div data-mb-solution="sh-answer-13-2" data-mb-for="sh-13-2">

**解答 13.2.** 若取正点，开嵌入的直接像在该点的茎为 $A$，拉回后源空间为单点，右边也为 $A$，比较映射就是恒等。若取负点，有与正半轴不交的邻域，左边的茎为单点集。拉回源空间也空，右边为单点集，比较映射为唯一的双射。原点处左边仍为 $A$ 而右边为单点集，比较映射把所有元素映到同一点。

</div>

<div data-mb-solution="sh-answer-13-3" data-mb-for="sh-13-3">

**解答 13.3.** 若有同构，在两张开图上的局部基中分别由单位 $a(t)\in k[t]^\times$、$b(u)\in k[u]^\times$ 给出。由于域上非零多项式乘积的次数为次数之和，这两个单位都是非零常数。在交上比较 $e_V^{(m)}=t^m e_U^{(m)}$ 的两种像，得

$$
t^m a(t)=b(t^{-1})t^n .
$$

在 Laurent 多项式环中两个非零单项式相等，指数必相同，所以 $m=n$。反向，同一个 $m$ 的两张图及换基公式相同，由恒等映射给出同构。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 开集为 $\varnothing,\{b\},\{a,b\}$。空集截面是零，$\{b\}$ 上任意 $B$ 中的元素均是截面，而整个开集上要取 $(x,u(x))$，故截面空间与 $A$ 同构。限制到 $\{b\}$ 保留第二坐标，按这两个识别就是 $u:A\to B$。最小开集分别为 $U_a=\{a,b\}$、$U_b=\{b\}$，故相应茎为 $A,B$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 设不可比点为 $x,y$，两单点集合均开。图没有跨点相容条件，(14.1) 给全局截面 $k\oplus k$。若预层在每个非空开集都取 $k$、限制为恒等，与空交相关的匹配没有条件。于是可在 $\{x\}$ 上取 $0$，$\{y\}$ 上取 $1$；这是一对匹配截面，但任一全局截面只能限制出两个相等的值，无法粘合。所以这不是一层。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 按 $a,b,c$ 顺序，$F=(0,0,k)$、$G=(k,0,k)$、$H=(k,0,0)$。在 $a$ 处 $G\to H$ 是恒等，在 $c$ 处 $F\to G$ 是恒等，在 $b$ 处全为零，逐点短正合。全局时，在 $F$ 中来自两个下点的值都为零，迫使 $c$ 处也为零，所以 $\Gamma F=0$。在 $G$ 中 $b$ 处同样迫使 $c$ 为零，$a\to c$ 恒等又迫使 $a$ 为零，故 $\Gamma G=0$。在 $H$ 中 $c$ 处本就为零，$a$ 处任意值相容，所以 $\Gamma H=k$。于是逐点满射 $G\to H$ 取全局截面后成为 $0\to k$，不再满射。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 用 (14.2) 对 $F=P_y(k)$，得到
$$
\operatorname{Hom}(P_x(k),P_y(k))
 \cong\operatorname{Hom}_k(k,P_y(k)_x)
 \cong \begin{cases}k,&y\le x,\\0,&y\not\le x.\end{cases}
$$
当 $y\le x$，$P_x$ 支持的上闭集较小，取任意标量乘在共同支持即可。虽然图的结构映射沿偏序正向，两个表示图之间的这类自然变换却按 $y\le x$ 出现。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 由支持可见 $S_a=I_a(k)$ 是内射，$S_b=P_b(k)$ 是投射。令 $Q=(k\xrightarrow{1}k)$。有自然满射 $Q\twoheadrightarrow S_a$，在 $a$ 处恒等、在 $b$ 处零。若有截面，截面在 $a$ 必为恒等，在 $b$ 为零，经过 $Q$ 的结构映射时给出恒等而不是零，违反自然性，所以 $S_a$ 不是投射。又有自然单射 $S_b\hookrightarrow Q$，在 $b$ 处恒等、在 $a$ 处零。若有收缩映射 $Q\to S_b$，在 $b$ 处须恒等，在 $a$ 处为零；将它与 $Q$ 的恒等箭头比较，一边为恒等，一边为零，也矛盾。所以 $S_b$ 不是内射。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 复形为 $A\oplus B\oplus C\xrightarrow{\delta}C\oplus C$，其中 $\delta(u,v,w)=(w-f(u),w-g(v))$。所以零次上同调可由配对 $(u,v)$ 表示，条件是 $f(u)=g(v)$，即 $\ker((f,-g):A\oplus B\to C)$。一次上同调是余核。用 $(x,y)\mapsto x-y$，先消去对角子空间；$\delta$ 的像在这个差映射下等于 $\operatorname{im}f+\operatorname{im}g$，因为差为 $-f(u)+g(v)$，且对角本身已在 $\operatorname{im}\delta$ 中（令 $u=v=0$）。因此 $H^1\cong C/(\operatorname{im}f+\operatorname{im}g)$。没有三点严格链，所以高于一次全为零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 一次链依次取 $a<b,a<c,b<c$，于是
$$
C^0=A\oplus B\oplus C,\quad C^1=B\oplus C\oplus C,\quad C^2=C,
$$
$$
\delta^0(u,v,w)=(v-fu,w-gfu,w-gv),\qquad
\delta^1(x,y,z)=z-y+gx.
$$
零次循环为 $(u,fu,gfu)$，所以 $H^0\cong A$。$\delta^1$ 显然满射，故 $H^2=0$。若 $(x,y,z)$ 在其核，则 $z=y-gx$；取 $(u,v,w)=(0,x,y)$ 就有 $\delta^0(u,v,w)=(x,y,z)$，故 $H^1=0$。不存在更高次链。这个直接结果与在最小点 $a$ 求值的一般结论相符。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 严格两点链有 $rs$ 条，三点链没有。故复形只有 $k^{r+s}\xrightarrow{\delta^0}k^{rs}$，在每条链取两端点值的差。因为 $r,s\ge1$，任一下层点与所有上层点相连，任意两点通过这些边可以相通，所以所有边差为零当且仅当所有点的值相同。故核为一维，秩为 $r+s-1$。于是 $H^0=k$，$H^1$ 是维数 $rs-(r+s-1)=(r-1)(s-1)$ 的向量空间，其余全零。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 有限复形中，置 $Z^q=\ker\delta^q$、$B^q=\operatorname{im}\delta^{q-1}$，则 $\dim C^q=\dim Z^q+\dim B^{q+1}$，$\dim Z^q=\dim H^q+\dim B^q$。相加后作交错和，$B^q$ 的贡献两两抵消，故上同调交错维数等于上链空间的交错维数。式 (15.1) 的链因子在 $q=|\sigma|-1$ 次，维数 $\dim F_{\max\sigma}$，得所求。在例 15.3 中，零次链总贡献 $1$，一次链各贡献 $1$ 共 $2$，故右侧 $1-2=-1$，等于左侧 $0-1$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 按 $a,b,c$ 排列，$\Gamma H$ 中元素由 $(u,0,0)$ 表示。作为零上链，把它提升为 $G$ 中的 $(u,0,0)$。按照 $\delta^0$ 在 $a<c,b<c$ 上分别取末点值减起点传来的值，得 $(-u,0)$。其像在 $H$ 中为零，所以确属于 $F$ 的一次上链。由例 15.3，$H^1(F)=k^2/k(1,1)$，令差 $(x,y)\mapsto x-y$ 识别成 $k$；得到连接映射 $u\mapsto-u$，是同构。若改变提升，只改变一个来自 $F$ 的零上链，其一次微分在这个余核中为零，所以所得类不依赖提升。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** 因 $2$ 在 $\mathbb Q$ 中可逆，对 $m\in\mathbb Z/2$ 有 $1\otimes m=(1/2)\otimes 2m=0$，所以 $\mathbb Q\otimes_{\mathbb Z}M=0$。在每个 $q\ge0$，$C^q$ 有至少一个 $\mathbb Q$ 因子，重新结合张量便知它也是零。于是增广复形只是 $0\to\mathbb Z/2\to0\to\cdots$，在次数 $-1$ 不正合，核是整个 $M$。再次张量 $\mathbb Q$ 后，$M$ 也变零，整条复形为零而正合。这里是「检测零模」失败，不是张量不保持原来已正合的短正合列。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** 由于每个 $B=A\times A$ 因子带一个指标，插入单位会让所得系数不依赖新指标。于是
$$
(d^1c)_{ijk}=c_{jk}-c_{ik}+c_{ij}\qquad(i,j,k\in\{0,1\}).
$$
若它为零，取 $i=j=k$ 得 $c_{00}=c_{11}=0$；取 $(i,j,k)=(0,1,0)$，得到 $c_{10}=-c_{01}$。故 $c$ 由 $c_{01}$ 唯一决定。取 $m_0=0,m_1=c_{01}$，比较映射给 $(d^0m)_{ij}=m_j-m_i$，其四项恰是这个 $c$。反过来，三重差的公式直接消去所有 $m_i$，说明每个边界也是循环。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 该映射尊重乘法且对第一个因子的 $\mathbb C$ 作用线性。将张量积视为左 $\mathbb C$-模，它的基为 $1\otimes1,1\otimes i$，其像是 $(1,1),(i,-i)$，行列式 $-2i\ne0$，所以这个环映射为同构。在乘积中，$1\otimes c$ 对应 $(c,\bar c)$，而 $c\otimes1$ 对应 $(c,c)$。二者相同当且仅当 $c=\bar c$，所以等化子恰为 $\mathbb R\subset\mathbb C$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 两个局部化都是平坦模，有限直和保持平坦性，故 $B$ 平坦。若某个模张量 $B$ 后为零，则每个元素被某个二的幂以及某个三的幂同时消去；两个幂互素，它们的整数线性组合能等于一，故该元素为零。这证明忠实性。共同局部化是 $\mathbb Z[1/6]$，且两份局部化都嵌入 $\mathbb Q$。若 $a/2^u=b/3^v$，交叉相乘得 $3^v a=2^u b$。互素性迫使 $2^u\mid a$，所以共同值为整数。反过来整数在两图当然相同；局部化中的包含为单射，保证这个整数唯一。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 定义 $h^q(b_0\otimes\cdots\otimes b_q\otimes m)=\ell(b_0)b_1\otimes\cdots\otimes b_q\otimes m$ 对 $q\ge1$，并令 $h^0(b_0\otimes m)=\ell(b_0)m$。这些映射由 $A$-线性保证良定义。若在第一位插一，再用 $h$，通过 $\ell(1)=1$ 得到恒等；若在其他位置插一，则它与先 $h$ 再把插入位置左移一位相同。交替符号抵消后给 $hd+dh=\operatorname{id}$，在增广端也有 $h^0(1\otimes m)=m$。例子可取 $\mathbb Z\to\mathbb Z[\epsilon]/(2\epsilon,\epsilon^2)$，令 $\ell$ 取常数项。该环里 $\epsilon$ 是非零的二阶扭元，故将单射 $\mathbb Z\xrightarrow{\times2}\mathbb Z$ 张量后会出现核；它不是平坦模。这里增广正合来自已有收缩，不是平坦反射。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 标准映射是 $\rho(b\otimes m)=b\otimes1\otimes m$。把 $b$ 左乘任一标量只改变第一因子，得到第一条线性等式。乘掉两个 $B$ 因子，回到 $b\otimes m$。继续在第二份 $B\otimes_A M_0$ 上应用 $\rho$，得到 $b\otimes1\otimes1\otimes m$；这也正是直接在中间插入单位得到的结果。于是 (17.1) 全成立。等化条件为对 $B\otimes_A M_0$ 的两种插入相等，由第十六章的增广正合性，它的全部解恰是 $1\otimes M_0$，而且 $M_0\to1\otimes M_0$ 单射。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 拟下降的元素是 $N_0$ 与 $N_1$ 各选一份，使第一份经 $\varphi$ 恰为第二份，第二份经 $\varphi^{-1}$ 恰为第一份。因此匹配模为
$$
M=\{(m,\varphi(m)):m\in N_0\}.
$$
第一、第二坐标投影分别给 $M\cong N_0$ 与 $M\cong N_1$。扩标时 $(A\times A)\otimes_A M\cong M\times M$，$B$ 的两个幂等元选取各副本。第一副本用第一投影送到 $N_0$，第二副本用第二投影送到 $N_1$；二者都是同构。交叉识别正由同一个匹配对的两种坐标实现，故还原了 $\varphi,\varphi^{-1}$ 而不仅是还原了底层模。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 对任意实数 $a,b$，$a+bi$ 的两个固定分量是 $n_+=bi$、$n_-=-ai$。故
$$
\rho(1)=i\otimes(-i),\qquad
\rho(i)=1\otimes i,\qquad
\rho(2+3i)=1\otimes3i+i\otimes(-2i).
$$
用第一个张量因子的实基 $1,i$ 展开，$1\otimes(a+bi)$ 的 $i$ 分量为零，而 $\rho(a+bi)$ 的 $i$ 分量为 $-ai$。所以相等迫使 $a=0$；当 $a=0$ 时两个表达也确实相等。下降模是 $i\mathbb R$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 对 $M=A/I$，$B\otimes_A M\cong B/IB$，且 $M\to B\otimes_A M$ 对应自然映射 $A/I\to B/IB$。第十六章的增广正合性保证它单射。它的核恰由在 $B$ 中落入 $IB$ 的 $A$ 元素模去 $I$ 得到，因此 $IB$ 的逆像就是 $I$。若只有平坦，取 $\mathbb Z\to\mathbb Q$ 与 $I=(2)$。在 $\mathbb Q$ 中二可逆，故 $I\mathbb Q=\mathbb Q$，其逆像为整个 $\mathbb Z$，比 $I$ 大。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 从第一份走到第二份，再回到第一份所得是乘四；直接在第一份识别是恒等，所以在三重指标 $(0,1,0)$ 上余循环失败。在实际下降数据中，这两个相反方向的同构必互为逆，不能只检查各自是否可逆。若硬取匹配元素，就要求 $n_1=2n_0$ 以及 $n_0=2n_1$，故 $n_0=4n_0$，在 $\mathbb Q$ 上只能 $n_0=n_1=0$。所得零模不可能扩标成为原先的非零两份 $N$，因此它不能算有效下降。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解答。** 原仿射图上的模是 $\mathbb F_2$，故 $H^0(X,\mathcal F)=\mathbb F_2$，且 $H^j=0$ 对 $j>0$。新图为 $\operatorname{Spec}\mathbb F_2[x]$，拉回的模是 $\mathbb F_2[x]/(x)$，所以零次群仍为 $\mathbb F_2$，其余为零。零次比较就是 $\mathbb F_2\otimes_{\mathbb Z}\mathbb F_2\cong\mathbb F_2$ 的自然同构。在仿射上，没有另一个图的限制差分需要先取核，因此此处的同构并不要求新底模平坦。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** 定理 18.1 适用，因为局部化是平坦换底。原来的零次群为零，原来的一次群 $k[t]/(t)$ 局部化于 $t$ 后也变为零；更高次本来就是零。直接计算时，过渡仍是同一矩阵，但底环变成 $k[t,t^{-1}]$。将商层的截面 $1$ 抬升后的差仍为 $t x^{-1}$，所以连接映射仍是乘 $t$，现在却是同构。其核、余核都是零，与平坦换底的结论相同。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解答。** 换底后的连接映射仍是 $t:B\to B$。其核为 $(t^2)\subset B$，其余核为 $B/(t)$，故
$$
H^0(X_B,\mathcal E_B)\cong(t^2),\qquad H^1(X_B,\mathcal E_B)\cong B/(t).
$$
它们作为 $B$-模都同构于 $B/(t)$，但零次空间由商截面 $t^2$ 给出。在两图都选 $(0,t^2)^{\mathsf T}$，经旧过渡后额外的一项为 $(t^3x^{-1},0)^{\mathsf T}=0$，故这两个局部向量确实粘合，且其商截面非零。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解答。** 原复形的零次为零、一次为 $k[t]/(t^2)$，因为 $t^2$ 在 $k[t]$ 中不是零因子。模 $t$ 后微分为零，所以新复形的零次与一次都为 $k$。把零次生成元 $1$ 提升为 $1\in C^0$，其微分是 $t^2$；除以 $t$ 得 $t$，故连接映射将新零次的基送到 $[t]$。后者正是 $k[t]/(t^2)$ 被 $t$ 杀死的子空间的基。一次群则没有后续群来贡献额外项，正是原一次群模 $t$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解答。** 过渡的非对角项改为 $(t-1)x^{-1}$ 后，连接映射是乘 $t-1$。在 $k[t]$ 上它单射，因此整个族的 $H^0$ 仍为零，$H^1\cong k[t]/(t-1)$。在 $t=0$ 处连接映射变为乘 $-1$，故纤维的零次群也为零，零次比较是同构。切到 $t=1$ 时连接为零，纤维由于直接和得到一个零次截面，故 $0\to k$ 不是同构。用 (18.2) 也能区别这两点：原来的一次群没有非零 $t$-挠，却整个被 $t-1$ 杀掉。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 设 $|q|=p$。对 $H(q\otimes u)=h(q)\otimes u$，有
$$
(dH+Hd)(q\otimes u)
=(d_Qh+hd_Q)q\otimes u+
\bigl((-1)^{p-1}+(-1)^p\bigr)h(q)\otimes d_Du
=q\otimes u .
$$
若第二个复形有收缩 $h_D$，取 $H'(q\otimes u)=(-1)^p q\otimes h_D(u)$。此时两项中涉及 $d_Qq$ 的系数分别为 $(-1)^p$ 和 $(-1)^{p+1}$，相消；涉及 $D$ 的项都是正号，合成 $q\otimes(d_Dh_D+h_Dd_D)u=q\otimes u$。所以两种情况下都可确实收缩，而符号位置不同。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** $\mathcal O(-3)$ 只有一阶非零，维数二；$\mathcal O(1)$ 只有零阶非零，维数二。故 $\mathcal O(-3,1)$ 只有一阶非零，维数为四。$\mathcal O(-2)$ 和 $\mathcal O(-3)$ 都只有一阶非零，维数分别是一、二。因此 $\mathcal O(-2,-3)$ 仅二阶非零，维数为二。分别用两条直线的坐标 $x,y$，其两条一阶 Laurent 基是 $[x^{-1}]$ 与 $[y^{-1}],[y^{-2}]$；二阶基为
$$
[x^{-1}]\otimes[y^{-1}],\qquad [x^{-1}]\otimes[y^{-2}].
$$

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 记两个交集的函数环为 $L,L'$，两边图上的函数限制像之和为 $S\subseteq L$、$S'\subseteq L'$。双复形的总二次项就是 $L\otimes_k L'$，其余更高项皆零，因为每边只有两张图。来自 $(0,1)$ 的边界是 $S\otimes_k L'$，来自 $(1,0)$ 的边界是 $L\otimes_k S'$（竖向的负号不改变其像）。取两者的商得到
$$
(L\otimes_k L')/(S\otimes_k L'+L\otimes_k S')\cong (L/S)\otimes_k (L'/S').
$$
这里只用到依次取商的张量右正合性。题给的 $p,q$ 分别给两个商的非零元素；可取两个线性泛函分别把这两个元素送到一，其张量作用在 $[p]\otimes[q]$ 上为一，故该张量非零。双复形比较说明它确是积上的二阶上同调类。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** $\mathbf P^1$ 上 $h^0(\mathcal O(a))-h^1(\mathcal O(a))=a+1$ 对正、负次数都成立。由 Künneth 逐次取交错和，两个因子的群次数相加且维数相乘，故 $\chi=(a+1)(b+1)$。$\mathcal O(2,-3)$ 只有一阶非零，维数六；$\mathcal O(-2,-2)$ 只有二阶非零，维数一。对于次数不能由 Euler 示性数恢复，更直接的核对是 $\mathcal O(0,0)$ 的零次是一维而更高群为零，它与 $\mathcal O(-2,-2)$ 都给 $\chi=1$，非零群所在的次数却不同。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 总次数零、一次、二次的模分别为 $A,A^2,A$；在一次中按 $C^1\otimes C^0$、$C^0\otimes C^1$ 的顺序排列。总微分为
$$
d^0(x)=(t x,t x),\qquad d^1(u,v)=-t u+t v.
$$
$t$ 在 $A$ 中不是零因子，故 $H^0=0$，而 $d^1$ 的核恰是对角线 $\{(u,u):u\in A\}$；除掉像 $\{(tx,tx):x\in A\}$，得 $H^1\cong A/(t)$。$d^1$ 的像是 $(t)$，故 $H^2\cong A/(t)$。单个 $C$ 只在一次有 $A/(t)$；若只张量两个上同调群，便仅得到二次的 $A/(t)\otimes_A A/(t)\cong A/(t)$，遗漏总一次群。这说明即使两复形的各项都是自由模，也不能把用于域的分裂步骤搬到这个环上。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 零次坐标为 $(a,b,c)$，一次差分为 $(c-a,c)$。两个分量同时为零恰当 $a=c=0$，所以全局截面是 $(0,b,0)$ 所成的一维空间；沿边读到的是零。对任意 $(u,v)\in k^2$，取 $c=v,a=v-u,b=0$ 就得到该差，故 $d$ 满射，$H^1=0$。高于一次没有复形项，群也全零。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 两端虽指向同一顶点，但取值 $a,b$ 是由两张不同映射读出的；$d(a,b)=b-a$，故 $H^0=\{(a,a)\}$，而因 $d(0,b)=b$，其余各次都零。若把两端错用成同一个映射，会使两个分量总相同，差分恒零，错误地得到 $H^0=k^2$、$H^1=k$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 将原边按原取向切成两段，设新顶点值为 $y\in N_e$，原端点值分别为 $x_0,x_1$。两段的输出是
$$
u=y-\rho_{e,0}x_0,\qquad v=\rho_{e,1}x_1-y .
$$
在来源把 $y$ 换成 $u$，且保留其他顶点坐标；这是可逆的。在目标把 $(u,v)$ 换成 $(u+v,u)$。第一分量是原来那一条边的差，第二分量恰是新增的来源坐标。其余边的微分完全没变，因为新顶点不接别的边。故新复形等于旧复形加上 $N_e\xrightarrow{\mathrm{id}}N_e$，所以各次上同调保持。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 令三个顶点坐标为 $x_1,x_2,x_3$。差分为
$$
d(x_1,x_2,x_3)=(x_2-x_1,\ x_3-x_2,\ 2x_1-x_3).
$$
若此输出为 $(u,v,w)$，三分量相加就是 $x_1$，故唯一原像为 $x_1=u+v+w$、$x_2=x_1+u$、$x_3=x_2+v$。这个反解没有除以 $2$，即使特征二第三项变成 $-x_3$，所有推导也成立。$d$ 为同构，全部上同调为零。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 这个层在边内部有茎 $A$，在端点茎为零；非零边值不能延拓到含端点的相连小半段。常值层在两个端点也有茎 $A$，两个映射均为恒等，边上的常值可延到端点。前一层的复形是 $0\to A$（$A$ 位于一次），故 $H^0=0$、$H^1=A$；后一层则为 $A\oplus A\xrightarrow{(a,b)\mapsto b-a}A$，核为对角 $A$，余核为零。两者高于一次都为零。闭区间的拓扑相同，差异来自系数层，并不违反常值层的无环性。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 在坐标 $(x,y,z)$ 下，$(1-M)(x,y,z)=(-y,0,-z)$，所以核由 $e_1$ 张成，像为 $\langle e_1,e_3\rangle$，一次余核可用 $[e_2]$ 作为基。逆矩阵是 $\begin{pmatrix}1&-1&0\\0&1&0\\0&0&1/2\end{pmatrix}$，故 $(1-M^{-1})(x,y,z)=(y,0,z/2)$。核仍相同，像也相同；这正是由目标端的 $-M^{-1}$ 将原差分变换所得到的。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 取 $(x,y)$ 作根坐标，差分为
$$
D(x,y)=\bigl((-y,0),(0,-x)\bigr).
$$
第一矩阵固定方向要求 $y=0$，第二矩阵要求 $x=0$，所以共同固定空间为零。差分像由 $(e_1,0)$、$(0,e_2)$ 张成，与它补的两个坐标方向 $(e_2,0)$、$(0,e_1)$ 的余类给出 $H^1$ 的一组基。高次为零。负号改成正号时也不影响这些核与像，因此特征二亦同。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 分别把边差用末端模作坐标，则形式为 $x_1-Px_0$ 与 $x_2-Qx_1$。全局截面是 $(a,Pa,QPa)$，由根值 $a$ 唯一决定。若指定边差 $u,v$，可取 $x_0=0$、$x_1=u$、$x_2=v+Qu$，确实得到 $u,v$，故一次余核为零。这正是一棵树在两个具体坐标中的消元。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 整系数的复形为 $\mathbb Z\xrightarrow{\times 2}\mathbb Z$，所以 $H^0=0,H^1=\mathbb Z/2\mathbb Z$。模二后它成为 $\mathbb F_2\xrightarrow{0}\mathbb F_2$，两次均为 $\mathbb F_2$；模三后仍是乘 $2$，可逆，所以两次均零。三种情况下更高次全零。如果先在整系数下取核，再张量 $\mathbb F_2$，零核仍为零；但把复形先模二，原来单射的乘 $2$ 变成零映射，整份零次项变成新核。也就是这里的系数变化不保持原单射，不能先取上同调再逐项张量。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** $1-M_1$ 和 $1-M_2$ 分别为 $\operatorname{diag}(-1,-2)$ 和 $\operatorname{diag}(-1,-3)$，在 $\mathbb Q$ 上均可逆，所以两份系统所有上同调都零。若层同构，在根纤维上必给同构 $S$ 并满足 $S M_1=M_2 S$，因为沿闭路做搬运与层同构交换。可是 $M_1$ 的迹为 $5$，$M_2$ 的迹为 $6$，共轭不可能改变迹。换根处基也只做共轭，不能将一个矩阵变为另一个。无同调不等于搬运已经平凡，也不能凭此识别两份系统。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** 在 $U_0$ 写 $z=X_1/X_0$，相对于 $e_0$ 和 $e_0^{\otimes2}$ 的系数分别是 $(z,z)$。在 $U_1$ 写 $w=X_0/X_1$，相对于 $e_1$ 和 $e_1^{\otimes2}$ 的系数是 $(1,w)$。重叠上 $e_1=z e_0$，旧系数分别乘 $z^{-1}$ 和 $z^{-2}$，正好成为 $1,z^{-1}=w$。但在 $[1:0]$ 两系数都为零，所以这是整个仿射空间商栈的对象，不是去掉原点后的商栈对象。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** 自同构为乘某个单位 $\lambda=a+b\epsilon$，其中 $a\in k^\times$，并要求 $\lambda\epsilon=\epsilon$。该等式就是 $a=1$，因此自同构为 $1+b\epsilon$（$b\in k$），群律对应 $k$ 的加法。模 $\epsilon$ 后，截面为零，任何 $k^\times$ 都是新对象的自同构，而原群的约化像只有 $1$。原截面 $\epsilon$ 不是零函数，故对象不全局落在零截面；它也不是单位，在唯一的余域中值为零，故同样不落入非零开补。两种断言分别检验函数本身与其每点的余域值。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** 该对数据按定理 22.5 给出的态射是恒等的 $\mathbf P^1\to\mathbf P^1$。若线丛平凡，全局两个系数都是 $\mathbf P^1$ 上的正则函数；由标准两图求交，$k[z]\cap k[z^{-1}]=k$，所以它们只能是常量，产生的态射必为常值，不可能与恒等态射相同。标准两图上却分别可写为 $(1,z)$ 和 $(w,1)$；重叠上的识别乘以变化的单位。只看全局函数元组的轨道，剔掉了需要这种重叠数据才能存在的对象。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** 令 $I=(a_0,\ldots,a_n)\subseteq A$。若 $I=A$，换底当然仍是单位理想。反之若 $IB=B$，则 $B\otimes_A(A/I)\simeq B/IB=0$；忠实平坦使 $A/I=0$，故 $I=A$。一般线丛可逐个开集选标架，并将权重截面写成系数；换标架只是分别乘单位，不改变这些系数生成的理想。于是 fppf 平凡化后若没有共同零点，下降回来的单位理想条件仍成立。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** 两截面的和为 $1$，因此 $D(t)$ 与 $D(1-t)$ 覆盖底。在 $D(t)$ 上用 $t$ 作标架，坐标为 $(1-t)/t$。在 $D(1-t)$ 上用 $1-t$ 作标架，坐标为 $t/(1-t)$；重叠上二者互为倒数，便是射影直线两图的换图关系。$t=0$ 处第一截面为零，像不属于第一图；$t=1$ 处第二截面为零，像不属于第二图。虽线丛全局平凡，仍不存在一张标准图能覆盖整张像。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** 前三组各只在一项非零，支持权重的最大公因子分别为 $2,3,5$，稳定子因而为 $\mu_2,\mu_3,\mu_5$。第四组的支持权重是 $2,3$，第五组是 $2,3,5$，最大公因子都是 $1$，稳定子平凡。特征二时，$\mu_3,\mu_5$ 在代数闭域上的根互异；只有 $\mu_2$ 在域上只给单位点，却在 $K[\epsilon]/(\epsilon^2)$ 上含 $1+\epsilon$。所以是第一组给出该现象。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 任一单位写成 $\lambda=a+b\epsilon$，$a\ne0$；在特征三且 $\epsilon^2=0$ 时 $\lambda^3=a^3$。若 $\lambda^3=1$，因 $a^3-1=(a-1)^3$，在域中只能 $a=1$。故
$$
\mu_3(R)=\{1+b\epsilon:b\in K\},\qquad
(1+b\epsilon)(1+c\epsilon)=1+(b+c)\epsilon .
$$
$\mu_3(K)$ 自身只有 $1$，模 $\epsilon$ 会把整份上述群送到它。而普通射影直线作为集合值函子对应的离散群胚，在每个测试环上的任一点都只有恒等自同构，非平凡的无穷小群不能在那里出现。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 权重为 $a$ 时，$y^j$ 的余作用是 $y^j\otimes z^{aj}$。因为 $k[z]/(z^b-1)$ 以 $1,z,\ldots,z^{b-1}$ 为基，$z^{aj}=1$ 当且仅当 $b\mid aj$。不同的 $y$ 次数各自独立，所以所有不变多项式恰由满足此条件的单项式张成。写 $g=\gcd(a,b)$，则该条件等价于 $b/g\mid j$，不变环为 $k[y^{b/g}]$。在 $a=4,b=6$ 时为 $k[y^3]$；即使特征整除 $6$，首一关系的除法仍给同一组基，计算不变。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 到普通射影直线的两像分别为 $[0:1]$ 与 $[0:2]$，它们相同。在商栈中，从第一组到第二组的线同构若乘 $\lambda$，须将第二张量幂上的 $1$ 送到 $2$，所以 $\lambda^2=2$。它在 $\mathbb Q$ 中无解，例如素数 $2$ 处平方的阶为偶数。令 $K=\mathbb Q[r]/(r^2-2)$，其导数 $2r$ 是单位，故 $\operatorname{Spec}K\to\operatorname{Spec}\mathbb Q$ 是有限 étale 满覆盖；此时乘 $r$ 就是同构。这正是 $s_1$ 非零图在归一其二次幂时需要的取根覆盖，原域缺的不是普通射影坐标，而是一份允许的归一标架。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 普通坐标由 $[s_0^{\otimes m}:s_1]=[X_0^m:X_1^m]$ 给出。在 $X_0\ne0$ 图上用 $X_0$ 作标架，有 $v=(X_1/X_0)^m$；在 $X_1\ne0$ 图上，$X_1$ 本身已满足 $e^{\otimes m}=s_1$，所以这时无需再作取根覆盖。以此为标架，$y=X_0/X_1$ 且 $u=y^m$。二者在重叠上逐项相乘得 $1$。$X_0=0$ 处只有权重 $m$ 的坐标非零，稳定子为 $\mu_m$；普通射影坐标虽在该处可取 $u=0$，但坐标自身不保留这个群。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**练习 24.1 解答。** 根图为 $\operatorname{Spec}k[t,z]/(z^3-t)\cong\operatorname{Spec}k[z]$，群 $\mu_3$ 乘在 $z$ 上，底坐标为 $t=z^3$。在 $k[z]$ 中，不变项正是次数为 3 的倍数的单项式，故不变环为 $k[z^3]=k[t]$。若 $z\ne0$，稳定子方程 $(\lambda-1)z=0$ 迫使 $\lambda=1$；$z=0$ 时稳定子为 $\mu_3$。特征不等于 3 时它有三个不同的几何点，特征为 3 时多项式是 $(\lambda-1)^3$，只有一个几何点而长度仍为 3，因此不能用几何点数替换稳定子群概形。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**练习 24.2 解答。** 取 $M=\mathbb Q m$，$v=m$，标记 $\varphi(m^{\otimes2})=2$（在底线丛的现有标架下）。这样确有 $\varphi(v^{\otimes2})=2$，故是有理的栈对象。归一标架为 $c m$，须满足 $2c^2=1$；写 $z=c^{-1}$ 则是 $z^2=2$ 的 $\mu_2$ 扭子。它在 $\mathbb Q$ 上没标架，不等于原对象不存在。因为 $v$ 是标架，任何保持 $v$ 的线丛自同构都为恒等；其余标记约束不引入新的自同构。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**练习 24.3 解答。** 两个截面平方都是零，因此确实分别给一个对象。但线丛同构把零截面仍送到零，不能送成非零的 $\eta$；两对象不同构。对第二个对象，取 $\lambda=1+c\eta$，其中 $c\in k$。特征为 2，且 $\eta^2=0$，所以 $\lambda^2=1$，并且 $(\lambda-1)\eta=c\eta^2=0$。任一 $c\ne0$ 给非平凡自同构；它在几何点上都变成单位。这也说明「截面在几何点为零」不足以判定截面与零相等。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**练习 24.4 解答。** 射影直线的两个标准仿射图上线丛是平凡的；重叠单位为 $c\,t^n$，换两边标架可去掉常量 $c$，从而用次数把 Picard 群认成 $\mathbb Z$。$\mathcal O(1)$ 代表 1，不能写成 $r$ 的倍数，所以此根 gerbe 没有全局对象。在任一平凡标架图上可取平凡根并由标架定出标记，故局部非空。去掉指定有理点后，沿该点的除子根栈与原开集同构，自同构平凡；根 gerbe 在剩余开集的对象仍有 $\mu_r$ 自同构。即使在特征整除 $r$ 时几何点数可能减少，$\mu_r$ 长度仍为 $r>1$，并非平凡群概形，故不能同构。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**练习 24.5 解答。** 纤维积对象指定两份根与各自的标记；两类自同构相互独立，故稳定子是两个稳定子群概形的积。在两个点之外是平凡群；在 $D_0$ 处第二截面是标架，得到 $\mu_r$；在 $D_\infty$ 处同理得到 $\mu_s$。把两点改为一个点后，在该点两份根截面都为零，稳定子为 $\mu_r\times\mu_s$，没有额外的标记关系强迫把两个群元等同。此积一般也不是 $\mu_{rs}$；例如特征零时 $\mu_2\times\mu_2$ 的每个元素的阶至多为 2。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**练习 25.1 解答。** 以 $z^p=t$ 写 $B$，它有 $k[t]$ 基 $1,z,\ldots,z^{p-1}$，第 $j$ 个幂为 $j$ 次。通用根在线图上平凡，取其规范标架 $m$；因为稳定子 $\lambda$ 会把纤维标架乘 $\lambda$，把纤维移回再读截面的余作用为 $\lambda^{-1}$，于是 $m$ 是 $-1$ 次。尽管特征 $p$ 时 $\mu_p(\bar k)=\{1\}$，坐标代数 $k[\zeta]/((\zeta-1)^p)$ 中 $\zeta$ 仍不是常数 1（其差是非零幂零元），故真正的群概形角色仍有权 1，非零。由定理 25.1，$\mathcal M$ 不从底下降。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**练习 25.2 解答。** 用同一个规范标架 $m$，$m^{\otimes j}$ 为 $-j$ 次，所以不变截面的系数必须是 $B_j=k[t]z^j$，这里 $0\le j<r$。故全局截面模自由秩一，生成元是 $z^j m^{\otimes j}$。若 $0\le j,k<r$ 且 $j+k\ge r$，把 $\mathcal M^{\otimes r}$ 由标记认成底平凡线，$m^{\otimes r}$ 对应底标架，而 $z^{j+k}=t z^{j+k-r}$。于是两份生成截面相乘，变成较小指数的生成截面再乘 $t$。因此「通用线为挠类」并不表示通用截面处处可逆。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**练习 25.3 解答。** $\mathbf P^2$ 的 Picard 群由超平面类生出：有理截面把线丛表示成除子，而每个不可约曲线由某个不可约齐次多项式给出，次数表明其类是超平面的相应倍数；把线丛限到射影直线可验证超平面类没有有限阶。记 $H$ 为其拉回，$M$ 为根线类。$D$ 度数为 2，故唯一关系是 $4M=2H$。换生成元为 $M$ 与 $Q=H-2M$ 后，关系恰是 $2Q=0$，所以群为 $\mathbb ZM\oplus(\mathbb Z/2)Q$。也可用权确认 $Q$ 非零：$H$ 权 0，而 $Q$ 的权是 $-2=2$（模 4）。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**练习 25.4 解答。** 在两个点各自的小开集上，另一份除子截面是标架，故另一份根栈等于底开集；在两点之外双方都等于底。于是 (25.1) 的局部证明分别在两个点应用，恰好是两份权都为零时才下降，而底拉回仍单射。两条通用根线的权对分别为 $(1,0)$ 与 $(0,1)$，在 $\mathbb Z/2\oplus\mathbb Z/4$ 中生出全群。若一条底拉回和两个根幂的张量积平凡，先由权得两个幂分别被 2 和 4 整除，再用底的拉回单射读完关系。因此令 $H$ 为底超平面类，有且只有 $2M_0=H$、$4M_\infty=H$。消去 $H$，得 $\mathbb Z M_\infty\oplus(\mathbb Z/2)(M_0-2M_\infty)$；挠生成元的权对为 $(1,2)$，确实非零。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**练习 25.5 解答。** 目标的第一坐标截面拉回为 $u^a$。在源点 $[0:1]$ 的坐标 $u/v$ 下，它的零阶精确为 $a$，且没有其他零点。若有根截面 $\tau$ 和标记，标记在局部只乘一个单位，不影响零阶；$\tau^{\otimes r}$ 的零阶必须是 $r$ 的倍数，所以 $r\mid a$。反过来写 $a=rq$，选 $\mathcal O(q)$ 和截面 $u^q$，其 $r$ 次幂有标准同构到 $f^*\mathcal O(1)=\mathcal O(a)$，并把截面送到 $u^a$。因此恰好在所说条件下有提升。该计算用局部参数的次数，特征整除 $a$ 时也不用改条件。

</div>

## 第二十六章

[返回章末习题](26_quotient_stack_invariants_and_reynolds_projection.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 单项式 $x^iy^j$ 不变恰当且仅当 $i+j$ 为偶数。指数同为偶数时用 $u,w$ 表示，同为奇数时再乘 $v=xy$，故这三项生成不变环，且有 $uw=v^2$。在抽象商环中，用关系可将所有项规整成 $u^a w^b v^c$，其中 $c=0,1$；这些单项式的像为 $x^{2a+c}y^{2b+c}$，指数对互异，故不存在进一步的线性关系。于是自然满射亦单射。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 若 $m/s\in(S^{-1}M)^G$，对每个 $g$ 有 $s_g\in S$ 使 $s_g(g(m)-m)=0$。有限乘积 $r=\prod_g s_g\in S$ 固定在 $G$ 下，并杀掉所有差，故 $rm\in M^G$，而 $m/s=rm/(rs)$。所以自然映射满。若不变分子给的分式在 $S^{-1}M$ 中为零，就有某个 $t\in S$ 杀掉该分子；该同一等式已在子模 $M^G$ 内成立，故亦单。只使用 $G$ 有限，以便所有分母可以一次清掉，不需要群阶可逆。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 先商去 $t=z^2$，得到 $M\otimes_B N=(k[z]/(z^2))e$。作用分别把 $e$ 变为 $-e$，把 $ze$ 变为 $ze$，故不变量为 $k(ze)$。先取不变量 $M^G=B(ze)$，再张量 $N=k$，也得到一个维数一的向量空间，生成元仍由 $ze$ 代表。若改做 $M/zM$，是在简化的原点模掉 $z$（而不是 $z^2$），只有 $ke$，它带非平凡符号，在特征不为二时无不变量。后者的环是 $k$，前两个对应的是保有幂零 $z$ 的整个底点纤维。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 传递性使一个不变向量在所有基点处的系数相同，故不变量由 $u=\sum_{x\in S}x$ 张成。增广把 $u$ 送到 $|S|\in k$，而目标平凡模 $k$ 的每个元素都不变。原增广是满射，因为基点送到 $1$；若 $|S|$ 在 $k$ 中为零，取不变量后的箭头为零，故不再满。若 $|S|\ne0$，它在这个具体例子中仍为满射，即使 $|G|$ 本身在域中为零也不能只凭群阶就认定这个例子会失败。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 把一个等变 $A$ 线性映射 $\alpha$ 送到 $n\mapsto\alpha(1\otimes n)$；由于 $1\otimes n$ 不变，其像属于 $M^G$，且这是 $B$ 线性的。反向对 $B$ 线性 $f:N\to M^G$ 定义 $\alpha(a\otimes n)=a f(n)$。平衡关系保证良定义，且 $g(af(n))=g(a)f(n)$，故等变。两式互逆，因为 $1\otimes n$ 张成扩标模。群阶可逆时，对 $M=A\otimes_B N'$，定理 26.2 给 $(A\otimes_BN')^G=N'$；用上述同构即知任意两个拉回模之间的等变态射恰来自底上态射。

</div>

## 第二十七章

[返回章末习题](27_diagonalizable_stabilizers_and_modular_classifying_cohomology.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 对平凡模应用 $ \operatorname{Hom}_R(-,k)$ 后，每个次数是 $k$，微分从次数零开始交替为 $0,m,0,m,\ldots$。若 $m=0$，所有微分为零，故每次同调都是 $k$。若 $m\ne0$，乘 $m$ 可逆，在奇次该乘法的核为零，在正偶次该乘法的像覆盖全部；只剩第零次 $k$，它就是平凡模的不变量。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 对正则模，微分仍交替为乘 $g-1$ 与乘 $\mathcal N$，但这些算子不再是平凡系数时的标量零。第零次为 $\ker(g-1)=k\mathcal N$。在奇次，$\ker(\mathcal N)=\operatorname{im}(g-1)$，因为乘 $\mathcal N$ 取系数和乘 $\mathcal N$，而相邻基差张成系数和为零的部分。在正偶次，$\ker(g-1)=\operatorname{im}(\mathcal N)$，两者均为 $k\mathcal N$。故所有正次同调为零。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 该线只在权 $w\bmod m$ 有分量，故若 $w=0\bmod m$ 则不变量整条线，其他情形不变量为零。因为取零权对所有表示均正合，所有高次导出都为零，不随 $w$ 变。特征 $p$ 的 $\mu_p(k)$ 只有 $1$；若只看这些点，会把 $w=1$ 的线错认成平凡线，从而错算出一维的第零次不变量。余作用 $e\mapsto e\otimes t$ 在 Hopf 代数中仍不等于 $e\otimes1$，正确的第零次为零。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 写 $B=k[z^3]$。对权 $1$ 的标架 $e_1$，零权要求幂次 $j\equiv2$，故直像由 $z^2e_1$ 在 $B$ 上生成；余单位的像为 $z^2Ae_1$。对权 $2$ 的标架 $e_2$，同理是 $B(ze_2)$ 与 $zAe_2$。两条等变线模按 $A$ 张量后，标架 $e_1\otimes e_2$ 的权为 $1+2=0\bmod3$，其不变量为 $B(e_1\otimes e_2)$。若先取两份不变量再相乘，只给 $z^3(e_1\otimes e_2)$ 所生成的子模；这里的第二个因子带非零权，不能套上一章对底上拉回因子的投影公式。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 因为在特征二中 $g^2(u)=u+2v=u$、$g^2(v)=v$，这确是 $C_2$ 作用。子模 $kv$ 及商 $M/kv=k\bar u$ 都平凡。但 $g(au+bv)-(au+bv)=av$，故不变量只有 $kv$；任何提升商生成元的向量都有 $u$ 系数为一因而不是不变的，所以没有等变分裂。相比之下，$\mu_2$ 的等变序列按权逐个正合；若两端都只有零权，中项也只有零权。它就是普通向量空间的短正合列，取线性分裂即为等变分裂。

</div>

## 第二十八章

[返回章末习题](28_projective_line_diagonal_and_two_line_bundle_resolution.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 在 $X_0\ne0$ 的图令 $x=X_1/X_0$，平凡化所给线丛后，行是 $(1,x)$，列是 $(-x,1)^{\mathsf T}$，前者满，核恰由后者自由生成。在 $X_1\ne0$ 的图取 $x'=X_0/X_1$，则行变为 $(x',1)$，列为 $(-1,x')^{\mathsf T}$，同样满且核由该列生成。两图覆盖 $X$，故原来的层列正合。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 对 $H^0(\mathcal O(1))$ 取 $Y_0,Y_1$，对 $H^0(\mathcal O(2))$ 取 $Y_0^2,Y_0Y_1,Y_1^2$。乘 $X_0Y_1-X_1Y_0$ 得到
$$
\begin{pmatrix}-X_1&0\\ X_0&-X_1\\0&X_0\end{pmatrix}.
$$
用评价行 $(X_0^2,X_0X_1,X_1^2)$ 左乘，各列分别给 $-X_0^2X_1+X_0^2X_1$、$-X_0X_1^2+X_0X_1^2$，均为零；与对角三角得到的关系一致。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** (28.2) 左边用 $F(-1)=\mathcal O(-4)$，零次为零、一次三维；中项用 $F=\mathcal O(-3)$，零次为零、一次二维。由于 $F$ 自身作为复形只在零次出现，三角在这些次数的长正合列恰为
$$
0\to\mathcal O(-3)\to\mathcal O(-1)^3\to\mathcal O^2\to0 .
$$
两个倍数取自第一上同调，而不是用负数作为第零上同调的维数。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 若 $a\ne0$，在 $X_0\ne0$ 的图用 $x=X_1/X_0$，该式平凡化为 $b-a x$，恰在 $x=b/a$ 一重消失。在余下的唯一点 $[0:1]$ 取值为 $-a\ne0$。若 $a=0$，则 $b\ne0$、$p=[0:1]$，在 $X_1\ne0$ 的图取坐标 $u=X_0/X_1$，式子为 $bu$，也恰有一重零；剩下的点 $[1:0]$ 取值为 $b\ne0$。两种情况都没有除以零坐标。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 以 $Y_0$ 平凡化，乘 $Y_0$ 为恒等，乘 $Y_1$ 为 $y$ 乘法 $N=\left(\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right)$。所求矩阵为 $X_0N-X_1I$。在 $X_0\ne0$ 的图令 $x=X_1/X_0$，余核生成元 $e_0,e_1$ 满足 $-xe_0+e_1=0,\ -xe_1=0$，故余核是由 $e_0$ 生成的 $k[x]/(x^2)$。它保留一个非零幂零方向，不是两个长度一的直和。

</div>

## 第二十九章

[返回章末习题](29_kronecker_modules_and_projective_line_derived_equivalence.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** $M_1=H^0(\mathcal O(m))$ 是次数 $m$ 的二元齐次式空间，维数 $m+1$；$M_0=H^0(\mathcal O(m+1))$ 的维数为 $m+2$。预复合 $E_0\to E_1$ 的两份坐标映射，恰是在齐次式上分别乘 $X_0,X_1$，由 $M_1$ 送到 $M_0$。两条线丛的次数均非负，第一上同调为零，亦无更高上同调，故 $R(F)$ 集中在零次。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 两个空间分别为 $\operatorname{Hom}(\mathcal O,k(p))$ 和 $\operatorname{Hom}(\mathcal O(-1),k(p))$，都由点纤维的一维空间读出，没有更高上同调。选定该纤维标架后，预复合两条坐标映射分别在 $p$ 处乘 $a,b$。两个这样的一维双箭头同构，必由两个顶点的非零标量分别换基；两条箭头因而同乘一个非零标量。反之可通过换基实现任意这样的公倍数，所以恰在 $[a:b]$ 相同的时候同构。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 顶点 $0$ 的简单模就是 $P_0$，故 $L(S_0)=\mathcal O(-1)$。对 $S_1$，取分解 $0\to P_0^2\to P_1\to S_1\to0$，左箭头把两个生成元送到 $P_1$ 在顶点 $0$ 的两条箭头基。施加 $L$ 后得到放在次数 $-1,0$ 的复形 $\mathcal O(-1)^2\xrightarrow{(X_0,X_1)}\mathcal O$，由练习 28.1 的正合列向下扭一次，行满且核为 $\mathcal O(-2)$，故 $L(S_1)\simeq\mathcal O(-2)[1]$。另一方面 $\operatorname{Hom}_A(P_1,S_0)=0$，$\operatorname{Hom}_A(P_0^2,S_0)=k^2$，分解计算立即给 $\operatorname{Ext}^1_A(S_1,S_0)\simeq k^2$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 写 $p=[a:b]$、$q=[c:d]$。用 (29.1) 对第一个点对应的模取投射分解，再对第二个点取 Hom，得到 $k^2\to k^2$，在顶点标量 $(u_0,u_1)$ 上的微分为 $(c u_1-a u_0,d u_1-b u_0)$。其行列式为 $bc-ad$。若异点，行列式非零，核与余核都为零；若同点，两组非零坐标成比例，矩阵秩恰一，核与余核均为一维。由定理 29.2，核与余核分别就是层之间的 $\operatorname{Hom}$ 和 $\operatorname{Ext}^1$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 两顶点都为 $k^2$，以 $1,y$ 为基，箭头为 $(I,N)$，$N=\left(\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right)$。交换第一条箭头迫使两个顶点的端同态是同一个矩阵；交换第二条则要求与 $N$ 交换。直接乘矩阵得到所有这样的矩阵为 $uI+vN$，端同态空间二维。对应于 $k(p)\oplus k(p)$ 的表示为 $(I,0)$，端同态可任取一个二阶矩阵，空间四维。两者不可同构；零点相同不意味着局部幂零结构相同。

</div>



## 第三十章

[返回章末习题](30_projective_plane_diagonal_and_beilinson_filtration.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 用第二条直线的标架 $(y_0,1,y_2)$ 将第一条的向量 $(1,x_1,x_2)$ 减去 $x_1$ 倍，剩下 $(1-x_1y_0,0,x_2-x_1y_2)$。因此两个分量是
$$
1-x_1y_0,\qquad x_2-x_1y_2 .
$$
第一条迫使 $x_1$ 为单位，且 $y_0=x_1^{-1}$；第二条给 $y_2=x_2/x_1$。所以双商环就是 $k[x_1,x_1^{-1},x_2]$，这也正是第一图中同时满足 $X_1\ne0$ 的环。第一条关系在原多项式整环中非零；模去后余环是 $k[x_1,x_1^{-1},x_2,y_2]$，仍为整环。第二条在其中非零，所以两者按所写顺序组成正则序列。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 不扭转时，(30.3) 在零次上同调的映射 $W\to H^0(\mathcal O(1))$ 把线性函数作为截面，正是恒等，其余线丛上同调为零，故 $Q^\vee$ 的全部上同调为零。扭转 $-1$ 时，中项 $W\otimes\mathcal O(-1)$ 无上同调，右项 $\mathcal O$ 只有一维零次，故 $Q^\vee(-1)$ 只有 $H^1=k$。扭转 $1$ 时，等式变为截面乘法 $W\otimes W\to\operatorname{Sym}^2 W$，是满射，两项的高次上同调均为零。故只有零次上同调，等于由 $w\otimes v-v\otimes w$ 张成的乘法核。取基，将六种无序二次基单项式分别读出，三个不同基对各有两个乘积相同的有序张量，它们的差各留一维，因此 $\bigwedge^2 W\to H^0(Q^\vee(1))$ 为同构。特征二中差写成和，三组支持在不同的基对上，仍线性独立；图式无需除以 $2$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 各扭转点层的高次上同调消失，因为它由仿射点的有限闭嵌入直接推出；零次分别为 $k,\mathcal L_p,\mathcal L_p^{\otimes2}$。因此三列直接组成局部自由分解
$$
0\longrightarrow \mathcal L_p^{\otimes2}\otimes\det Q^\vee
 \longrightarrow \mathcal L_p\otimes Q^\vee
 \longrightarrow\mathcal O
 \longrightarrow k(p)\longrightarrow0 .
$$
中间到右边的映射将 $s\otimes\lambda$ 送到 $\lambda(s)$，其中 $s\in\mathcal L_p$ 被看作 $V$ 的向量，$\lambda$ 是消灭当前直线的泛函。以 $p$ 的向量 $(1,0,0)$ 标记 $\mathcal L_p$。在 $X_0\ne0$ 的图内，若当前直线向量是 $(1,u,v)$，则这样的泛函有以 $(-u,1,0)$、$(-v,0,1)$ 为基的标架。从而映射分量是 $-u,-v$，同时消去两个变量，余核为 $k[u,v]/(u,v)=k$。其余地方至少一个局部分量可逆，余核消失，故这确是一点的层。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** $r=2$ 时 $\mathcal O(-1)$ 无上同调；$r=1$ 时只保留 $H^0(\mathcal O)=k$，因移位而在总次数 $-1$；$r=0$ 时只保留 $H^0(\mathcal O(1))=W$，在总次数 $0$。于是所得短正合列是
$$
0\longrightarrow Q^\vee\longrightarrow W\otimes_k\mathcal O
 \longrightarrow\mathcal O(1)\longrightarrow0 .
$$
在一个点代表的直线 $\ell$ 上，第一映射把 $(V/\ell)^\vee$ 的函数通过商映射延拓为 $V$ 上消灭 $\ell$ 的函数，第二个映射把这些函数限制到 $\ell$。所以这不是任意选取两项同维的序列，而正是 (30.3) 的对偶万有序列。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** $r=0,1$ 分别为 $\mathcal O(-1),\mathcal O(-2)$ 的全局复形，无上同调；只剩 $r=2$ 列的 $\mathcal O(-3)$。在三重交叠上，$X_0^{-1}X_1^{-1}X_2^{-1}$ 的总齐次次数为 $-3$，三个指数均负，故按 (30.5) 它给出 $H^2$ 的一个基。它的 Čech 次数是 $2$，列次数是 $-2$，总上同调次数为 $0$。保留的层为这条一维上同调线张量 $\det Q^\vee$；按式 (30.3)，选择坐标基以标记常数线后，得到的就是 $\mathcal O(-1)$，不带导出移位。

</div>

## 第三十一章

[返回章末习题](31_beilinson_quiver_and_projective_plane_derived_equivalence.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 取三个幂等元、六个箭头 $a_{x_i},b_{x_i}$，再取 $b_{x_j}a_{x_i}$（$0\le i\le j\le2$）作为二次基。未加关系时每个 $i<j$ 的两条路径对应同一个二次单项式 $x_i x_j$；唯一需要的就是 $b_{x_j}a_{x_i}-b_{x_i}a_{x_j}=0$，共三条，且分属不同基对所以独立。已选六个二次基元的像正好是六个单项式，没有再多关系。

逐顶点取 $P_j e_i=e_j A e_i$，可得维数向量
$$
\dim P_0=(1,0,0),\quad
\dim P_1=(3,1,0),\quad
\dim P_2=(6,3,1).
$$
箭头 $a_w=e_1 a_w e_0$ 在右模上要从 $M e_1$ 开始右乘，结果落在 $M e_0$；$b_w$ 同理由顶点 $2$ 指向 $1$。这就是右模箭头与端同态本身方向相反的原因。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 对 $S_1$，(31.3) 给 $0\to W\otimes P_0\to P_1\to S_1\to0$。应用 $L$，成为放在 $-1,0$ 次的 $W\otimes\mathcal O\to\mathcal O(1)$；它是没有共同零点的坐标给出的评价满射，核为 $Q^\vee$。因此 $L(S_1)\simeq Q^\vee[1]$。

对 $S_2$，同理有
$$
0\longrightarrow\bigwedge^2 W\otimes P_0\longrightarrow W\otimes P_1
 \longrightarrow P_2\longrightarrow S_2\longrightarrow0 .
$$
在层侧它给出三项 $\bigwedge^2 W\otimes\mathcal O\to W\otimes\mathcal O(1)\to\mathcal O(2)$，位于 $-2,-1,0$ 次。这是三个坐标的 Koszul 序列去掉最左一项（若首个微分符号相反，将该项乘 $-1$ 即得同一复形）。完整序列左端为 $\bigwedge^3 W\otimes\mathcal O(-1)$。每点至少有一个坐标为单位，完整 Koszul 复形局部可收缩，故只有截断后 $-2$ 次保留这一核。结论为
$$
L(S_2)\simeq\bigl(\det W\otimes_k\mathcal O(-1)\bigr)[2].
$$
不选择 $W$ 的体积基，$\det W$ 就应保留。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 用非零泛函 $\alpha,\beta\in W^\vee$ 分别表示 $p,q$，两个模的相邻箭头族都用各自同一个泛函。对 $M_p$ 的投射分解取 $\operatorname{Hom}_A(-,M_q)$；每个 $\operatorname{Hom}_A(P_i,M_q)$ 按 $e_i$ 处的值认成 $k$。于是计算 Ext 的三项依次为 $k^3,\ W^\vee\oplus W^\vee,\ \bigwedge^2 W^\vee$，由 (31.4)–(31.5) 读出
$$
\begin{aligned}
(c_0,c_1,c_2)&\longmapsto (c_1\beta-c_0\alpha,\ c_2\beta-c_1\alpha),\\
(\xi,\eta)&\longmapsto \alpha\wedge\xi-\beta\wedge\eta .
\end{aligned}
$$
若 $p=q$，可选 $\beta=\alpha$，首映射的核为三数全相同、秩为二；第二映射的像为 $\alpha\wedge W^\vee$，也有秩二。于是 $j=0,1,2$ 的维数为 $1,2,1$。若 $p\ne q$，两泛函线性无关，首映射单射，第二映射满射（补第三基向量，三个基本外积均可生成）。总维数依次是 $3,6,3$，故这一复形无上同调，所有 Ext 都为零。任何 $j>2$ 的 Ext 由投射分解的长度知为零。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 第 $i$ 个顶点的复形是 $R\Gamma(X,\mathcal O(3-i))$。三处扭转非负，高次均消失，$H^0$ 的维数按单项式为 $(10,6,3)$。路径长度为正的理想是幂零的，必杀死每个简单模；商代数 $k^3$ 的三个坐标简单模恰是 $S_i$。所以在有限右模的 Grothendieck 群中，逐点维数给出三个简单组分的重数。用解 31.1 的三个投射维数向量解方程：
$$
(10,6,3)=1(1,0,0)-3(3,1,0)+3(6,3,1),
$$
即 $[R(\mathcal O(3))]=[P_0]-3[P_1]+3[P_2]$。在几何侧，三个坐标无公共零点，因此完整 Koszul 复形在扭转后给
$$
0\longrightarrow\det W\otimes\mathcal O
 \longrightarrow\bigwedge^2 W\otimes\mathcal O(1)
 \longrightarrow W\otimes\mathcal O(2)
 \longrightarrow\mathcal O(3)\longrightarrow0 .
$$
在 Grothendieck 群中取交替和，得到 $[\mathcal O]-3[\mathcal O(1)]+3[\mathcal O(2)]$，由 $L(P_i)=E_i$ 与模侧相合。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 对简单模 $S_2$ 的分解取 $\operatorname{Hom}_A(-,S_0)$。$S_0 e_1=S_0 e_2=0$，而 $S_0e_0=k$，所以前两项为零，末项为 $(\bigwedge^2 W)^\vee$。于是 $\operatorname{Ext}^2_A(S_2,S_0)$ 是一个三维非零空间。有此下界，再用定理 31.1 给出的长度二上界，有限维右模范畴的整体维数恰为二。

几何侧 $L(S_0)=\mathcal O$，且解 31.2 给出 $L(S_2)=(\det W\otimes\mathcal O(-1))[2]$。因此二阶扩张在几何侧为从 $(\det W\otimes\mathcal O(-1))[2]$ 到 $\mathcal O[2]$ 的导出 Hom，也就是 $\operatorname{Hom}_k(\det W,W)$。将 $\varphi\in(\bigwedge^2 W)^\vee$ 送到对三向量外积的收缩，
$$
w_1\wedge w_2\wedge w_3\longmapsto
\varphi(w_1,w_2)w_3-\varphi(w_1,w_3)w_2+\varphi(w_2,w_3)w_1 ,
$$
给出两个三维空间的自然同构：对一组基的三种对偶外积，收缩分别给三个基向量（可能差一个符号），所以这就是所需的行列式配对。

</div>


## 第三十二章

[返回章末习题](32_relative_diagonal_and_rank_two_projective_bundles.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 第二条线用 $(y,1)$ 张成，在商空间可用第一基向量标架；向量 $(a,b)$ 的商坐标是 $a-yb$。代入第一条线的 $(1,x)$ 得截面方程 $1-xy=0$。它使命题中的商环成为 $R[x,x^{-1}]$：在商中 $y$ 是 $x$ 的逆，反过来将 $y$ 送到 $x^{-1}$ 给逆同构。若 $m(x,y)\in M[x,y]$ 非零，取它的最高总次数非零齐次部分；乘 $-xy$ 后，该部分移到总次数高二的位置，非零且不被乘一的部分抵消。故即使 $M$ 有挠，乘 $1-xy$ 仍单射。两个同坐标图里用差变量，混合图里用 $1-xy$，所描述的同一个相对对角线有相同的方案结构。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 两图交叠能同时来自两张图的齐次二次式，恰由 $X_0^2,X_0X_1,X_1^2$ 生成。若向量标架变换，线性坐标按其对偶变换，再对这些二次式作代入就是二阶对称幂的换基；这与特征无关，不需要在混合项上除以二。总次数为 $-1$ 时，没有两个非负指数之和为 $-1$，故核给的零次截面为零；也没有两个负整数之和为 $-1$，故交叠每一项都来自至少一张图，余核给的一次上同调同样为零。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** $Rp_*(\mathcal O_X(1)\otimes\mathcal L)=\mathcal O_Y$，$Rp_*\mathcal O_X(1)=\mathcal V^\vee$。所以三角来自
$$
0\longrightarrow\mathcal Q^\vee\longrightarrow p^*\mathcal V^\vee
\longrightarrow\mathcal O_X(1)\longrightarrow0.
$$
(32.4) 中间箭头由限制到对角线而来，沿纤维便在所选子线上评价底向量的线性形式。在 $[1:x]$ 图中，若形式坐标为 $(a,b)$，评价是 $a+bx$；显然满射，核由 $(-x,1)$ 张成。这恰是在线上取零的形式，也正是商线的对偶 $\mathcal Q^\vee$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 把源的 $\mathcal L$ 移到目标变成 $\mathcal L^\vee=\mathcal O_X(1)$，再用拉回与推前的导出伴随和投影公式，得
$$
\operatorname{RHom}_X(\mathcal L\otimes p^*U,p^*W)
=\operatorname{RHom}_Y(U,W\otimes\mathcal V^\vee).
$$
若底仅一点且 $U=W=k$，这是放在次数零的二维空间。反方向则是 $\operatorname{RHom}_Y(W,U\otimes Rp_*\mathcal L)$，因 $Rp_*\mathcal L=0$ 而全为零。因此半正交没有要求两方向都无态射，也不能用“直和互不相干”代替它。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 记纤维嵌入 $j:X_y\hookrightarrow X$，用 $k_y$ 表底点的结构层。$F\otimes\mathcal L=j_*\mathcal O_{X_y}$，其推前是 $k_y$；$F$ 的推前是该底点上带系数 $\mathcal V_y^\vee$ 的层。两个高次直像都为零，因为纤维上的 $\mathcal O$ 和 $\mathcal O(1)$ 无一次上同调。$p$ 平坦，故 $p^*k_y=j_*\mathcal O_{X_y}$，从而第一项为 $j_*(\mathcal Q^\vee|_{X_y})$，第二项为 $j_*(\mathcal V_y^\vee\otimes_k\mathcal O_{X_y})$。两项的映射就是该纤维上对选定子线的评价序列的直像，余核是 $F$。两项都仍以同一纤维为支撑，在底点以外拉回的是零层。

</div>

## 第三十三章

[返回章末习题](33_hirzebruch_surface_cohomology_and_exceptional_blocks.md#习题)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 三个底次数为 $2,0,-2$。由 (33.3)，$h^0=3+1+0=4$，$h^1=0+0+1=1$，$h^2=0$。一次上同调来自 $j=2$ 的 $\mathcal O_Y(-2)$，正是该项没有系数截面的同一个底分量。可用的最大 $j=1$，所以全部全局截面含一个 $u$ 因子；取 $j=1$ 且系数为非零常数即只消失一次。这给沿 $\Sigma$ 的最小阶一。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 当 $a=1$，底次数 $1,0,-1$，零次维数为 $2+1=3$。可写的项是 $\lambda u^2+\mu uv$，其中 $\lambda$ 为一次底系数、$\mu$ 为常数；没有 $v^2$ 项，所以 $\Sigma$ 固定一次。除此没有底点：若 $u\ne0$，选择在指定底点非零的 $\lambda$，只保留首项即可。当 $a=2$，三个底次数为 $2,1,0$，零次维数为 $3+2+1=6$，二次纯项 $u^2,v^2$ 都有全局系数可用。任一点至少有其中一项的坐标非零，再选该底点非零的系数，故无底点。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** $D\cdot\Sigma=2(-3)+5=-1$，$D\cdot f=2$，而 $D\cdot\Sigma_\infty=D\cdot(\Sigma+3f)=-1+6=5$。任一有效代表若不含 $\Sigma$，与 $\Sigma$ 的交数是局部非负交数之和，不可能为负，故必含 $\Sigma$。式 (33.5) 则给 $2-\lfloor5/3\rfloor=1$，还证明存在恰含一次的代表，并未只说“至少一次”。另一条截线不是固定分量：只取 $u^2$ 并选非零底系数，在 $\Sigma_\infty$ 的一般点不消失。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 相对余切为 $\mathcal L\otimes\mathcal Q^\vee=\mathcal O_X(-2\Sigma-ef)$；底余切拉回是 $\mathcal O_X(-2f)$。在余切短正合列中取行列式就得 $K_X=-2\Sigma-(e+2)f$。由三只交数，
$$
(K_X+\Sigma)\cdot\Sigma=e-(e+2)=-2,\qquad
(K_X+f)\cdot f=-2 .
$$
两者都与截线、纤维本身为射影直线的典范度数一致。对 $\omega_X=\mathcal M_{-e-2,-2}$，Serre 对偶转成 $\mathcal M_{0,0}=\mathcal O_X$。式 (33.3) 给 $h^0(\mathcal O_X)=1$、$h^1=h^2=0$，故对 $\omega_X$ 依次得到 $0,0,1$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 第一项 $\mathcal O_Y(\beta-\alpha)$ 的次数至少为 $-1$，不贡献一次。第二项一次维数为 $\max(e+\alpha-\beta-1,0)$。依 $\alpha$ 为行、$\beta$ 为列排列，得
$$
\begin{pmatrix}
\max(e-1,0)&\max(e-2,0)\\
e&\max(e-1,0)
\end{pmatrix}.
$$
$\operatorname{Hom}_X(U_0,V_0)$ 的维数是 $1+\max(1-e,0)$，在 $e=0$ 时为二，其余为一。当 $e=0$，上表全零，且其他方向、同块的正次扩张也消失，例外列为强。当 $e=1$，$\alpha=1,\beta=0$ 的格已非零；当 $e=2$，这一格及两个对角格非零，因此两者均不强。生成性并不受这几个非零高次态射破坏。

</div>


## 第三十四章

[返回章末习题](34_point_blowup_pushforward_and_exceptional_sheaf.md#习题)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解。** 第一图要求 $b\ge0$，第二图要求 $b\le a$，并把 $x^at^b$ 写成 $u^{a-b}y^a$。所以 $x^3t^2$ 来自两图，在第二图是 $uy^3$，其共同截面是 $xy^2$。$x^2t^{-3}$ 不来自第一图，来自第二图且为 $u^5y^2$。$x^2t^4$ 来自第一图，不来自第二图，因为其写法会要求 $u^{-2}y^2$ 而 $u$ 在第二整张仿射图上未必可逆。两个只来自一图的例子也都落在 Čech 差的像里，不会产生一阶上同调。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解。** 在第一图 $x$ 是 $E$ 的局部方程，在第二图局部方程为 $y$，所以 $\mathcal O_Y(E)$ 的标架分别可写为 $1/x,1/y$。交图上 $y=tx$ 给 $1/y=t^{-1}(1/x)$，在 $E$ 上正是 $\mathcal O_E(-1)$ 的标架关系。每张图里 $\mathcal O_Y\to\mathcal O_Y(E)$ 在标架下等于乘其局部方程，故余核分别是模 $x$ 或模 $y$ 的一条线。用刚得到的过渡因子粘合，就得到 $E$ 上的 $\mathcal O_E(-1)$，视为 $Y$ 上的层即 $T_E$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解。** 对线丛 $M$，第一个变量为 $M$ 的导出 Hom 可算 $R\Gamma(E,\mathcal O_E(-1)\otimes i^*M^{-1})$。当 $M=\mathcal O_Y(E)$，限制的逆是 $\mathcal O_E(1)$，得到 $R\Gamma(E,\mathcal O_E)=k[0]$，只有零次。若 $M=\mathcal O_Y(-E)$，逆的限制是 $\mathcal O_E(-1)$，得到 $R\Gamma(E,\mathcal O_E(-2))=k[-1]$，只有一次；例如用两图 Čech 算 $\mathcal O_E(-2)$ 时，交图的 Laurent 幂只剩 $t^{-1}$ 的余核类。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解。** 在 (34.1) 中 $R\pi_*T_E=0$，所以 $R\pi_*\mathcal O_Y\to R\pi_*\mathcal O_Y(E)$ 是同构，二者为 $\mathcal O_X[0]$。另一列中 $R\pi_*i_*\mathcal O_E$ 是 $k_p[0]$，因为 $H^0(E,\mathcal O_E)=k$ 且无高阶上同调。$\mathcal O_X\to k_p$ 是在 $p$ 取值：两张吹起图上的共同截面限制到 $E$ 都只读原函数的常数项。此态射满，核是 $I_p$。由长正合列得 $\pi_*\mathcal O_Y(-E)=I_p$，各正次数推前为零，故 $R\pi_*\mathcal O_Y(-E)\simeq I_p[0]$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解。** 由拉回全忠实性，前两个导出 Hom 分别等于 $R\Gamma(X,\mathcal O_X(-1))=0$ 和 $R\Gamma(X,\mathcal O_X(1))=k^3[0]$。前者全消失是射影平面的线丛计算，后者由三个独立的线性齐次坐标产生零次截面且无高阶项。第三者用伴随等于 $R\operatorname{Hom}_X(\mathcal O_X(1),R\pi_*T_E)=0$，消失原因是例外曲线上的 $\mathcal O_E(-1)$ 无上同调，并不依赖 $H$ 的截面维数。

</div>

## 第三十五章

[返回章末习题](35_point_blowup_koszul_pullback_and_semiorthogonal_decomposition.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解。** 在 $k[u,y]$ 的复形中，列箭头是 $y(-1,u)^{\mathsf T}$，行箭头是 $y(u,1)$。$y$ 非零因子，故次数 $-2$ 无核。行箭头的像为理想 $(y)$，余核为 $k[u]$；它的核是 $k[u,y](-1,u)^{\mathsf T}$，模掉列像后得到 $k[u](-1,u)^{\mathsf T}$。在第一图，中间向量为 $(-t,1)^{\mathsf T}$。由于 $ut=1$，有 $(-1,u)^{\mathsf T}=u(-t,1)^{\mathsf T}$，而第一图向量乘 $u^{-1}$ 不等于第二图向量。与齐次坐标的 tautological 标架 $(1,t)$、$(u,1)$ 对照，这是 $\mathcal O_E(-1)$ 的变换因子。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解。** 有短正合列
$$
0\to I_E/I_E^2\to\mathcal O_Y/I_E^2\to\mathcal O_Y/I_E\to0 .
$$
作为 $Y$ 上的层，两端分别是 $i_*\mathcal O_E(1)$ 和 $i_*\mathcal O_E$，都在 $\mathcal C$；中间因此也在 $\mathcal C$。若这条列分裂，理想 $I_E$ 会作用为零，因为两个直和分量都是从 $E$ 推前。可是在第一图，$x$ 乘 $\mathcal O_Y/(x^2)$ 中的 $1$ 得到非零的 $x$，而 $x$ 正是 $I_E$ 的局部生成元，所以不分裂。这里支撑滤过是扩张，不是逐层投影拆开。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解。** 把 (34.1) 张量 $\pi^*L$ 得
$$
0\to\pi^*L\to\pi^*L(E)\to T_E\otimes_k L_p\to0.
$$
右项的原因是 $\pi^*L|_E=\mathcal O_E\otimes_k L_p$。若此列分裂，右项会嵌入线丛 $\pi^*L(E)$。然而局部的 $I_E$ 非零因子在右项上作用为零，在线丛上却单射，故没有这样的非零嵌入。因此扩张类非零。由 (35.4)，该扩张空间同构于 $\operatorname{Hom}_k(L_p,L_p)$，是一维；任意平凡化只是改变生成元的表示，而不是改变是否非零。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解。** 对 $F=\mathcal O_Y(E)$，上一章通过 (34.1) 把 $\mathcal O_X$ 同构到其推前；此同构正由 $\mathcal O_Y\to\mathcal O_Y(E)$ 的推前得到。所以伴随余单位是 (34.1) 的首个箭头，锥为 $T_E$。

对 $F=\mathcal O_Y(-E)$，余单位为 $L\pi^*I_p\to\mathcal O_Y(-E)$。在第一张图，用 Koszul 消解删除最右边的结构层便给 $L\pi^*I_p$ 的两项表示，其次数 $-1$ 到零的箭头是 $x(-t,1)^{\mathsf T}$，单射，所以它只有零次层。余单位在零次层由行 $(x,xt)$ 送到理想 $(x)$，满射，核由 $(-t,1)^{\mathsf T}$ 代表并被 $x$ 杀掉。另一图的核生成元为 $(-1,u)^{\mathsf T}$，过渡按 (35.1) 是 $\mathcal O_E(-1)$。所以余单位的核为 $T_E$、余核为零。把这条短正合列作成三角，所得锥是 $T_E[1]$，与刚才正扭转的情况相差一次移位。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解。** $R\pi_*F=0$ 由伴随给 $R\operatorname{Hom}_Y(L\pi^*B,F)=0$ 对每个 $B$。另一条件使从 $T_E$ 到 $F$ 的所有移位态射也消失。用 $R\operatorname{Hom}(-,F)$ 取三角得到长正合列，故对那些生成对象保持的零性质亦保持于有限锥、移位和直和因子。由定理 35.2 的生成性，所有对象到 $F$ 的态射都是零，特别是 $\operatorname{id}_F=0$，故 $F=0$。若只假设 $R\pi_*F=0$，可取 $F=T_E$；其恒等非零而推前为零。在 (35.3) 中第一项为零，第三项为 $T_E$ 自己，正落在例外块。

</div>


## 第三十六章

[返回第三十六章](36_punctured_disk_perverse_stalks_and_intermediate_extension.md)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** $T=1$，所以 $W_0=W_1=k^r$。$P_!$ 的茎全零、余茎在次数 $0,1$ 各为 $k^r$。$P_0$ 的茎只在次数 $-1$ 为 $k^r$、余茎只在次数 $1$ 为 $k^r$；事实上它是圆盘上的常值层 $[1]$。$P_*$ 的茎在次数 $-1,0$ 各为 $k^r$，余茎全零。两份发生在次数零的点贡献分别是 (36.4) 的子对象与商对象，不能根据在穿孔盘上三个限制一样就合并。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 在一维纤维上，$T-1$ 乘非零的 $\lambda-1$，于是 $W_0=W_1=0$。两条短正合列 (36.4) 的点层都只剩零，故三个反常对象同构。更直接地，$R^qj_*\mathcal L$ 对 $q>1$ 为零，且唯一可能的 $R^1$ 在原点为 $W_1=0$、开层也为零。故导出直像没有额外的正次层，平移后就是普通直像的平移。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** $T-1$ 把 $e_2$ 送到 $e_1$ 并杀掉 $e_1$，故 $W_0=ke_1$，$W_1=V/ke_1$，后者由 $[e_2]$ 生成。两份点层均是一维：$P_!$ 中被去掉的是以 $e_1$ 为基的子层；$P_*$ 中额外添上的是以 $[e_2]$ 为基的商层。不能说它们都由相同的纤维向量代表，因为 $e_1$ 经商映射恰为零。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 由伴随，$\operatorname{Hom}(i_*k,P)$ 的维数等于 $\dim H^0(i^!P)$；$\operatorname{Hom}(P,i_*k)$ 的维数等于 $\dim H^0(i^*P)$。因此依上题次序，$P_!$ 的两数为 $(\dim W_0,0)$，$P_0$ 为 $(0,0)$，$P_*$ 为 $(0,\dim W_1)$。这说明「没有原点的普通茎」并不能排除从点层进入的映射，必须检查余茎。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 在开层有平凡秩一系统为子和商的短正合列 $0\to k e_1\to V\to k[e_2]\to0$。假设套用 $j_{!*}(-[1])$ 后的三项在反常范畴仍组成短正合列，则给导出范畴中的三角。对它取原点茎，并取普通上同调。三个茎只在 $-1$ 次非零，故在该次数应得到不变向量的短正合列。但 $V^T=ke_1$ 到 $(V/ke_1)^T=k[e_2]$ 的映射是零，不满射，矛盾。这里不需要猜测哪个普通层的商仍是反常对象。

</div>

## 第三十七章

[返回第三十七章](37_nodal_normalization_intersection_cohomology_and_ramified_pushforward.md)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 归一曲线连通，故全局截面在两个分支的值相同。长正合段为
$$
 0\to k\xrightarrow{\simeq}k\xrightarrow{0}k
    \xrightarrow{\simeq}H^1(X;k)\to H^1(\mathbf P^1;k)=0 .
$$
第三个 $k$ 是原点差值层的全局截面，连接同态把它变成新的普通一次类。自然映射 $H^q(X;k)\to IH^q(X;k)\cong H^q(\mathbf P^1;k)$ 来自 (37.2) 左箭头；在次数一目标为零，在次数二是同构，因为点层没有正次上同调。它精确忘掉了由支撑在结点的差值生出的一次类。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 正规化是两条 $\mathbf P^1$ 的不交并。差值层的全局映射现在是 $k^2\to k,(c_1,c_2)\mapsto c_1-c_2$，满射，核是对角的 $k$。所以匹配常值给 $H^0(X;k)=k$，连接同态没有剩余差值可产生，于是 $H^1(X;k)=0$；次数二仍给 $k^2$，更高为零。交叉上同调等于正规化的上同调，故次数 $0,1,2$ 分别为 $k^2,0,k^2$。上一题的两分支在同一连通分量，原全局截面没有办法改变其差；本题两分量可各选自己的值，这就是一次群差异。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 在三个根的基 $e_0,e_1,e_2$ 上取 $Te_j=e_{j+1\bmod3}$，令 $\zeta=e^{2\pi i/3}$。对 $\lambda=1,\zeta,\zeta^2$，向量 $e_0+\lambda^{-1}e_1+\lambda^{-2}e_2$ 是特征值为 $\lambda$ 的特征向量；循环移位后利用 $\lambda^3=1$ 即可核对。特征值互不相同，三向量成基。只有 $\lambda=1$ 的那一份沿穿孔不变，其中间延拓茎在 $-1$ 次为 $\mathbb C$；另外两份的 $T-1$ 可逆，茎和余茎都为零。相加后仍仅一维的原点茎，与分歧覆盖原像为一个圆盘的计算吻合。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** $T$ 互换 $e_0,e_1$，故在特征二中 $T-1$ 的核和像都为 $k(e_0+e_1)$，余核是一维，由 $[e_0]=[e_1]$ 生成。由定理 36.1，(37.3) 在原点的茎只在 $-1$ 次为核，余茎只在 $1$ 次为余核。若平凡子系统是直和因子，则有平行的等变收缩 $\rho$，在 $e_0,e_1$ 上取相同值，从而 $\rho(e_0+e_1)=0$。它在不变子线不是恒等，矛盾。原点茎的维数和复系数时一样，但分裂行为不同。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 归一曲线去掉两个分支点是 $\mathbb C^\times$；绕两个缺点的正向小圈在其基本群中互为逆元，故两个单值化为 $\lambda$ 与 $\lambda^{-1}$，均不等于一。于是两个穿孔圆盘的 $T-1$ 都可逆，(36.4) 的点层全为零，有 $IC_X(\mathcal L)=Rj_*\mathcal L[1]$。对全局取超上同调后，$IH^q(X;\mathcal L)=H^q(\mathbb C^\times;\mathcal L)$。后者由圆上的两项复形 $k\xrightarrow{\lambda-1}k$ 计算，微分为同构，故全部为零。

</div>


## 第三十八章

[返回第三十八章](38_logarithmic_disk_connections_and_canonical_extensions.md)

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 取 $T$ 的辐角为 $\pi$，故满足 $e^{2\pi i R}=-2$ 且实部在 $[0,1)$ 的唯一值是
$$
 R=\frac12+\frac{\log 2}{2\pi i}=\frac12-\frac{i\log 2}{2\pi}.
$$
其指数的相位给 $-1$，绝对值给 $2$。方程为 $z y'=Ry$，联络则是 $\nabla=d-R\,dz/z$，所以从联络矩阵读出的留数为 $-R$ 而非 $R$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 由于 $N^2=0$，$\log(1+N)=N$，所以规范 $R=I/2+N/(2\pi i)$。水平解矩阵在覆盖上是
$$
 z^{1/2}\left(I+\frac{\log z}{2\pi i}N\right).
$$
加 $2\pi i$ 到 $\log z$ 后，第一因子变号；第二因子变成原第二因子乘 $I+N$，因为交叉的 $N^2$ 项为零。于是得到 $T=-(I+N)$。若 $N\ne0$ 而丢掉 $\log z$ 项，就只剩标量单值化 $-I$，原来的幂零部分消失。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 记 $R=\operatorname{diag}(1/4,3/4)$，$[R,E_{12}]=-E_{12}/2$，故 (38.2) 在一次给 $G_1=(2/3)E_{12}$。因 $E_{12}G_1=0$，二次右边为零，而只有一项非恒定 $A_1$，归纳知以后各 $G_h=0$。把 $G=I+(2/3)zE_{12}$ 代回，右边 $A(z)G-GR=zE_{12}+(2/3)z[R,E_{12}]=(2/3)zE_{12}$，等于 $zG'$；矩阵也是处处可逆的上三角幺阵。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 水平解写为 $y_2=v$、$y_1=z(C+2v\log z)$。正向绕行使 $\log z$ 多 $2\pi i$，故在 $(C,v)$ 上作用为
$$
 \begin{pmatrix}1&4\pi i\\0&1\end{pmatrix}.
$$
留数 $R=\operatorname{diag}(1,0)$ 满足 $[R,E_{12}]=E_{12}$，所以一次递推中的 $I-\operatorname{ad}R$ 杀掉该方向。由对角基上的交换算子，其他方向不能产生这一项；右边 $2E_{12}$ 恰无法被消去，这便是解里留下对数项的原因。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 若 $u'=a u/z$ 且将 $u$ 乘 $g(z)$ 送去 $v'=b v/z$，必须 $z g'=(b-a)g$，在对数覆盖上的解为 $g=c z^{b-a}$。除零态射外，恰在 $b-a\in\mathbb Z$ 时它是穿孔盘的单值函数；整数为正则在零处有零点，为负则有极点。若 $a,b$ 皆在选定条带，差的实部严格介于 $-1$ 与 $1$，这个整数只能是零，所以非零态射为常数，不会在原点失去可逆性或产生极点。

</div>

## 第三十九章

[返回第三十九章](39_logarithmic_de_rham_comparison_and_middle_extension.md)

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 在 (39.2) 中消去所有正幂后，常数微分为 $-R$。其核由第一坐标向量 $e_1$ 张成，余核由 $[e_1]$ 张成，所以 $\mathcal D_{\log}$ 的零次类代表为恒定截面 $e_1$，一次类代表为 $e_1\,dz/z$。中间延拓的未平移复形在常数项是 $V\xrightarrow{-R}RV$，其间仍有同一个零次核，但一次余核为零；具体而言 $e_1\,dz/z$ 的留数未落在后两个坐标张成的 $RV$ 中。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 若 $g(z)=\sum_{h\ge0}g_hz^h$，唯一全纯芽解是
$$
 f(z)=\sum_{h\ge0}\frac{g_h}{h-1/3}z^h .
$$
分母全非零，倒数有统一上界，故级数收敛。对数 de Rham 在原点的两个上同调群均为零。单值化 $T=e^{2\pi i/3}$，所以穿孔局部系统的 $T-I$ 也是可逆的；定理 36.1 的两份点层都消失，零延拓、中间延拓与导出直像同构（关于反常对象的共同平移都是 $[1]$）。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 因 $R^2=0$，积分 $e^{-sR}=I-sR$ 得
$$
 M(R)=2\pi i I-\frac{(2\pi i)^2}{2}R.
$$
一次常系数类是 $[e_2\,dz/z]$，因为 $RV=ke_1$。比较将它送到 $2\pi i e_2-\tfrac{(2\pi i)^2}2 e_1$ 的类；而 $T-I=2\pi i R$ 的像仍是 $ke_1$，所以在单值化余核中是 $2\pi i[e_2]$，非零。这样既看见幂零项在代表中出现，也看见它在余核中消失。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 此时 (39.2) 在所有 $h\ge0$ 的系数处乘 $h+1$，全为单位且倒数有界，故对数复形在原点无上同调。然而 $e^{2\pi iR}=1$，穿孔局部系统平凡，$Rj_*L$ 在原点的零次和一次各有一维。两者不可能拟同构。规范条件的重要之处是保住代表单值化不变与余不变的常数项；谱移到 $-1$ 后，即使单值化不变，选取的全纯延拓也已不同。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 在 $0$ 的方程留数已经是 $1/3$。令 $w=1/z$，在原标架 $e_0$ 下，无穷远的方程留数为 $-1/3$，因为 $dz/z=-dw/w$。若改标架 $e'=w^k e_0$，方程留数变为 $-1/3-k$；令 $k=-1$ 得规范值 $2/3$。因此无穷远延拓的标架是 $e_\infty=w^{-1}e_0=z e_0$，过渡函数正是 $\mathcal O_{\mathbf P^1}(1)$ 的过渡（例如标准标架分别由两齐次坐标给出），故次数是一。这也与按实际联络留数计算的和 $-1/3-2/3=-1$ 符号相反相吻合。

</div>
