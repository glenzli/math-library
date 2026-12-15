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
