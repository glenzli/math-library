# 第八章　Čech 复形与比较

用两个开弧覆盖圆周时，每一弧上的整数值局部常值函数都由一个整数描述。两弧的交却有两个分支。在一个分支上可以令两份表达相差一整周，在另一个分支保持相同。Čech 复形把这类交叠数据放在一次，并区分真正的粘合障碍与重新选取局部表达造成的差。

若有三个覆盖成员，还要在三重交叠检验这些差是否首尾相接。交替和同时记录了这条检验与前一层的换选规律。

## 8.1 从差到复形

设 $U$ 为开集，$\mathcal U=(U_1,\ldots,U_m)$ 为有限开覆盖，$F$ 为阿贝尔群层。记 $U_{i_0\ldots i_p}=U_{i_0}\cap\cdots\cap U_{i_p}$。定义

$$
\check C^p(\mathcal U,F)=
\prod_{i_0<\cdots<i_p}F(U_{i_0\ldots i_p}),\qquad
(\delta c)_{i_0\ldots i_{p+1}}=
\sum_{k=0}^{p+1}(-1)^k
c_{i_0\ldots\widehat{i_k}\ldots i_{p+1}}|_{U_{i_0\ldots i_{p+1}}}.
$$

帽子表示省略该指标。空交叠的取值为零群，没有满足条件的指标组时积也取零群。这里只在 $p\geq0$ 定义复形，其上同调记为 $\check H^p(\mathcal U,F)$。

复合 $\delta^2$ 中删掉同一对指标的项来自两个顺序。若在原组中位置为 $j<k$，先删 $j$ 再删原 $k$ 得符号 $(-1)^{j+k-1}$，反序得 $(-1)^{j+k}$。限制到最后的交叠相同，故抵消。零次核恰是匹配族，层条件给出 $\check H^0(\mathcal U,F)\cong F(U)$。为便于证明，也把限制映射 $F(U)\to\check C^0$ 看作增广项。

在两个开集的情形，$\delta(s_1,s_2)$ 为第二份截面在交叠上的限制减第一份的限制，因此一项交叠截面给出一次类，更换两份局部截面会加入一个这样的差。

## 8.2 松弛层的有限覆盖计算

**引理 8.1.** 若 $F$ 松弛，有限覆盖的增广 Čech 复形正合。

**证明.** 增广项与零次的正合已由层条件得到。对覆盖成员数 $m$ 归纳。$m=0,1$ 时正次数的群均为零。令 $W=U_m$、$V=\bigcup_{i<m}U_i$，旧覆盖记为 $\mathcal V=(U_i)_{i<m}$，交集覆盖记为 $\mathcal W=(U_i\cap W)_{i<m}$。对 $p>0$，将一个余链写成

$$
c=(a,b)\in \check C^p(\mathcal V,F)\oplus\check C^{p-1}(\mathcal W,F),\qquad
b_{i_0\ldots i_{p-1}}=c_{i_0\ldots i_{p-1}m}.
$$

对只含旧指标的新分量，$\delta c$ 就是 $\delta_{\mathcal V}a$。对末指标为 $m$ 的新分量，删去旧指标得到 $\delta_{\mathcal W}b$，删去末指标得到 $(-1)^{p+1}a$ 在交上的限制。因此

$$
\delta(a,b)=\bigl(\delta_{\mathcal V}a,\ \delta_{\mathcal W}b+(-1)^{p+1}a|_{\mathcal W}\bigr).
$$

在零次，第二个分量原本是 $s\in F(W)$，同一删除公式在第 $i$ 个交上给出 $s|_{U_i\cap W}-a_i|_{U_i\cap W}$。

若 $\delta c=0$，第一分量给出 $\delta_{\mathcal V}a=0$。由归纳假设，存在旧覆盖的余链 $a'$ 满足 $a=\delta_{\mathcal V}a'$。把 $a'$ 在含 $m$ 的所有分量补成零，得到原覆盖的余链 $\widetilde a'$，并将 $c$ 替换为 $c-\delta\widetilde a'$。替换后的旧分量为零，仍是闭元。现在上式给出 $\delta_{\mathcal W}b=0$。

若 $p>1$，归纳假设给出 $b' \in\check C^{p-2}(\mathcal W,F)$ 使 $b=\delta_{\mathcal W} b'$。把它放在含 $m$ 的分量中，旧分量取零，上式给出所求原像。若 $p=1$，$b$ 是交集覆盖上的匹配截面族，粘成 $s_0\in F(V\cap W)$。由松弛性把 $s_0$ 延拓为 $s\in F(W)$。取原覆盖的零次余链，在 $W$ 上为 $s$、在其余成员上为零。零次微分公式给出旧分量为零，含 $m$ 的分量恰是 $b$。两种情形都消去了经替换的闭元，再加回最初的边界便得原闭元的原像。$\square$

## 8.3 比较到导出全局截面

**定理 8.2（有限无环覆盖）.** 设 $\mathcal U$ 为有限开覆盖。若每个非空的有限交 $U_{i_0\ldots i_p}$ 上都有 $H^q(U_{i_0\ldots i_p},F)=0$ 对 $q>0$ 成立，则有自然同构

$$
\check H^n(\mathcal U,F)\cong H^n(U,F)\qquad(n\geq0).
$$

**证明.** 在 $U$ 上取内射分解 $I^\bullet$。定义双复形如下，横向为 Čech 微分，纵向为分解微分。

$$
B^{p,q}=\check C^p(\mathcal U,I^q),\qquad
d_{\mathrm{tot}}=\delta+(-1)^p d_I.
$$

限制与 $d_I$ 相容，故 $\delta d_I=d_I\delta$。对 $c\in B^{p,q}$，总微分平方的两个交叉项为 $(-1)^p\delta d_Ic$ 和 $(-1)^{p+1}d_I\delta c$。后一个号数来自先向右移动一列，故两项相消，纯横和纯纵的平方也分别为零。

每项内射层松弛，故每一横行由引理 8.1 在增广后正合。限制给出复形嵌入 $r:I^\bullet(U)\to\operatorname{Tot}B$，其像在第 $0$ 列。它进入总复形时，横微分为零，纵微分的符号为 $1$，所以确为复形映射。除去这个子复形后，在每一横行中，第 $0$ 项已除去增广像，所得横行从第 $0$ 项起正合。

设 $x$ 是该商中的一个总次数 $n$ 的闭元，且其非零分量的最大横次数为 $p$，对应 $q=n-p$。闭合方程在 $(p+1,q)$ 处为

$$
0=\delta x_{p,q}+(-1)^{p+1}d_I x_{p+1,q-1}=\delta x_{p,q}.
$$

最后一项为零，因为不存在更右边的分量。若 $p>0$，横行的正合性给出 $(p-1,q)$ 处的元素 $y$，使 $\delta y=x_{p,q}$。从 $x$ 减去 $d_{\mathrm{tot}}y$，只会在刚消去的位置和其左边一列发生改变。若 $p=0$，横行第一项的核为零，$x_{0,q}$ 已为零。有限次后，每个分量都被消去。因此商复形无环，$r$ 在上同调上为同构。

另一方面，$F\hookrightarrow I^0$ 给出嵌入 $\iota:\check C^\bullet(\mathcal U,F)\to\operatorname{Tot}B$，像在第 $0$ 行，纵微分为零。每列在次数 $0$ 的核恰由这个嵌入给出。正次数的纵向上同调是各交集上 $H^q(U_{i_0\ldots i_p},F)$ 的有限积，因为内射层限制到开集仍内射。无环假设使这个积为零；空交集上每个截面群为零。因此除去第 $0$ 行中的子复形 $\operatorname{im}\iota$ 后，所得纵列从第 $0$ 项起正合。

对这一商中的总闭元，取最大纵次数 $q$，其分量在 $(p,q)$。在 $(p,q+1)$ 处的闭合方程只剩 $(-1)^p d_Ix_{p,q}=0$，来自 $(p-1,q+1)$ 的横项已经为零。若 $q>0$，在 $(p,q-1)$ 找到 $y$，使 $d_Iy=(-1)^p x_{p,q}$。这样减去 $d_{\mathrm{tot}}y$ 时，其纵向部分正好消去 $x_{p,q}$，横向部分只改变更低纵次数。若 $q=0$，纵列第一项的核为零。逐项消去说明第二个商也无环，所以 $\iota$ 在上同调上为同构。

所求比较是 $H(r)^{-1}H(\iota)$。给定层态射 $F\to F'$，用命题 6.3 选择分解之间的复形映射。它与限制交换，因而诱导总复形映射，使 $r$ 与 $\iota$ 各自的比较方块交换。不同选择在全局截面的分解上诱导相同上同调映射，故比较是自然的。$\square$

若 $\mathcal V=(V_j)_j$ 是对 $\mathcal U$ 的另一个有限无环覆盖细化，取 $\lambda(j)$ 使 $V_j\subseteq U_{\lambda(j)}$。把旧余链延为交替余链，即交换两个相异指标改变符号，重复指标取零。细化映射可写成

$$
(\lambda^*c)_{j_0\ldots j_p}
=c_{\lambda(j_0)\ldots\lambda(j_p)}|_{V_{j_0}\cap\cdots\cap V_{j_p}} .
$$

交替余链的微分仍由删除公式定义。在有两个相同指标时，只有分别删去这两个位置的项可能非零，这两项将保留指标排成同一组时得到相反符号。故删除公式兼容交替延拓，且 $\lambda^*\delta=\delta\lambda^*$。同样的限制用在各 $I^q$ 上，给出两个双复形之间的映射。它与从 $I^\bullet(U)$ 的限制嵌入交换，也与从 Čech 复形的嵌入交换。因此在定理 8.2 下，细化映射对应于 $H^n(U,F)$ 的恒等，无论怎样选取 $\lambda$。

**推论 8.3（一次连接类的交叠公式）.** 设 $0\to F\to G\to H\to0$ 短正合，$\mathcal U$ 是 $F$ 的有限无环覆盖。若 $t\in H(U)$ 在各 $U_i$ 上有提升 $s_i\in G(U_i)$，则长正合列的连接类 $\partial t$ 在定理 8.2 的比较下由一次余链 $(s_j|-s_i|)_{i<j}$ 代表。每个差取在相应交叠上，并使用它在 $F$ 中的唯一原像。

**证明.** 取内射分解 $F\hookrightarrow I^\bullet$，把嵌入 $F\hookrightarrow I^0$ 沿 $F\hookrightarrow G$ 延拓为 $\lambda:G\to I^0$。令 $Q=I^0/F$，记 $j:Q\hookrightarrow I^1$ 为 $d_I^0$ 诱导的嵌入。$\lambda$ 在商上诱导 $\bar\lambda:H\to Q$，并给出原短正合列到 $0\to F\to I^0\to Q\to0$ 的态射。

在后一短正合列中，可用 $B^q=I^q\oplus I^{q+1}$ 分解中间项，用 $C^q=I^{q+1}$ 分解右项。微分在 $B$ 上取 $(a,c)\mapsto(d_Ia-c,-d_Ic)$，在 $C$ 上取 $-d_I$。增广分别为 $a\mapsto(a,d_Ia)$ 和 $j$，复形的短正合列用第一分量纳入及第二分量投影。$B$ 的闭元恰为 $(a,d_Ia)$，在正次数它是 $(0,-a)$ 的边界，故该分解正合。$C$ 的正合性来自原分解。依定理 6.4 的连接映射约定，$\bar\lambda(t)$ 在 $B^0(U)$ 可用 $(0,j\bar\lambda(t))$ 提升，其微分为 $(-j\bar\lambda(t),0)$。由自然性知原连接类由 $-j\bar\lambda(t)$ 代表。

在定理 8.2 的双复形里，令 $b$ 为零次余链 $(\lambda(s_i))_i$。其横微分是 $s_j-s_i$ 的 $F$ 原像在 $I^0$ 中的像，纵微分是全局截面 $j\bar\lambda(t)$ 的局部限制。因此总微分 $\delta b+d_Ib$ 表明横微分的类等于全局闭元 $-j\bar\lambda(t)$ 的类。这就是所需比较。$\square$

## 8.4 两个开弧的计算

对一般的两开集覆盖 $U=V\cup W$，仍可用交叠计算导出截面。对内射分解 $I^\bullet$ 的每一项，松弛性使下面的差映射满射，层条件描述其核，故得到复形短正合列
$$
0\longrightarrow I^\bullet(U)\longrightarrow I^\bullet(V)\oplus I^\bullet(W)
\xrightarrow{\ (a,b)\mapsto b|-a|\ } I^\bullet(V\cap W)\longrightarrow0 .
$$
限制到任一开集后仍是内射分解。因此长正合列给出自然的 Mayer–Vietoris 片段
$$
\cdots\to H^n(U,F)\to H^n(V,F)\oplus H^n(W,F)
\to H^n(V\cap W,F)\to H^{n+1}(U,F)\to\cdots .
$$
若三处都无环，正次数就由零次截面的差映射计算。这说明两开集计算中各处的无环假设具体用在哪一步。

令 $X=S^1$，$F=\underline{\mathbb Z}$。取 $U_1=S^1\setminus\{(-1,0)\}$、$U_2=S^1\setminus\{(1,0)\}$。两者分别同胚于开区间，交集为两条开弧的不交并。沿同胚搬运层与分解可保持截面复形和上同调。由命题 7.6，两个开弧和它们的交对该系数层均无环。因此定理 8.2 适用。

零次、第 1 次和更高次的 Čech 复形为

$$
\mathbb Z\oplus\mathbb Z
\xrightarrow{\ (a,b)\mapsto(b-a,b-a)\ }
\mathbb Z\oplus\mathbb Z\longrightarrow 0.
$$

右侧两个分量依次对应上弧、下弧。核为对角 $\mathbb Z$。余核由 $(u,v)\mapsto u-v$ 识别为 $\mathbb Z$。从而

$$
H^0(S^1,\underline{\mathbb Z})\cong\mathbb Z,\qquad
H^1(S^1,\underline{\mathbb Z})\cong\mathbb Z,\qquad
H^n(S^1,\underline{\mathbb Z})=0\quad(n\geq2).
$$

可在 $U_1$ 上给圆周恒等映射取角变量 $t\in(-1/2,1/2)$，在 $U_2$ 上取角变量 $t\in(0,1)$，其中圆上的点写作 $\exp(2\pi i t)$。第二份角变量减第一份，在上弧为 $0$，下弧为 $1$，给出 Čech 类 $[(0,1)]$。因而两份局部提升的差在余核中为生成元。对单开集覆盖 $(X)$，则该覆盖的所有正次 Čech 群为零。它的唯一成员已经有非零 $H^1$，没有满足定理 8.2 的无环条件。

**算例 8.4（三弧细化）.** 用 $t\bmod\mathbb Z$ 参数化圆周。取 $V_0,V_1,V_2$ 为圆周上距 $0,1/3,2/3$ 分别小于 $1/5$ 的弧。相邻中心的圆周距离是 $1/3<2/5$，故三弧覆盖。各两重交恰有一段弧，三重交为空。具体地，$V_0$ 在 $[0,1)$ 的部分为 $[0,1/5)\cup(4/5,1)$，$V_1$ 和 $V_2$ 在该坐标中的区间分别是 $(2/15,8/15)$ 和 $(7/15,13/15)$，由此可直接检验这些交叠。

以指标对 $(0,1),(0,2),(1,2)$ 的顺序写一次项，差映射为

$$
(a_0,a_1,a_2)\longmapsto(a_1-a_0,\ a_2-a_0,\ a_2-a_1).
$$

它的像恰是满足 $d_{01}+d_{12}-d_{02}=0$ 的整数三元组。必要性由相减得出，充分性可取 $(a_0,a_1,a_2)=(0,d_{01},d_{02})$。无三重交，因此 $d_{01}+d_{12}-d_{02}$ 识别一次上同调为 $\mathbb Z$。将 $V_0$ 分到 $U_1$，将 $V_1,V_2$ 分到 $U_2$。$V_0\cap V_1$ 落在上弧，$V_0\cap V_2$ 落在下弧，而 $V_1\cap V_2$ 的两个指标同属 $U_2$。于是两弧覆盖的余链 $(u,v)$ 限制成 $(u,v,0)$，其一次坐标仍为 $u-v$。这给出比较映射在本例中的直接验算。

## 8.5 常值层与奇异上同调

两弧计算用到了开区间上的常值层无环。闭区间、圆盘或球面也会遇到常值层，判断它们的上同调时，可以从几何上熟悉的奇异单纯形出发。需要解释的是，一条奇异余链可以在任意大的单纯形上取值，层化却只保留每点附近的值。重心细分使这份局部信息足够计算上同调。

固定阿贝尔群 $A$。对开集 $V$，令 $C_p(V)$ 为以连续映射 $\Delta^p\to V$ 为基的自由阿贝尔群，微分 $\partial$ 为带交替符号的面限制。奇异余链是 $C^p(V;A)=\operatorname{Hom}_{\mathbb Z}(C_p(V),A)$，余链微分为 $c\mapsto c\circ\partial$。开集包含诱导限制映射。令 $\mathcal S_A^p$ 为这一预层的层化。局部常值函数 $V\to A$ 在各个 $0$ 单纯形上求值，给出复形增广 $\underline A\to\mathcal S_A^\bullet$。每条 $1$ 单纯形的两个端点在同一连通分支，所以该增广落在闭元中。空集上的各群均为零。

**定理 8.5（常值层比较）。** 设 $X$ 为度量空间，且每点有一族可缩开邻域形成邻域基。对每个 $p\geq0$，层化比较给出奇异上同调与层上同调的同构

$$
H^p_{\mathrm{sing}}(X;A)\xrightarrow{\ \sim\ }H^p(X,\underline A).
$$

这个同构关于系数群同态和开集限制自然。

**证明。** 先取 $x\in X$ 处的茎。层化保持茎，滤过余极限与取上同调交换，因此茎复形的上同调为 $\varinjlim_{x\in V} H^p_{\mathrm{sing}}(V;A)$。可沿可缩邻域基计算这份余极限。《代数拓扑》第五章的棱柱等式把收缩写成链同伦，取 $\operatorname{Hom}_{\mathbb Z}(-,A)$ 后给出上链同伦。非空可缩邻域的奇异上同调因而与一点相同，零次为 $A$，其余为零。零次的 $A$ 由常值余链给出，在缩小邻域时限制为恒等。这说明增广逐茎正合。 [《代数拓扑》定理 5.3](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/algebraic-topology/05_singular_homology.md)

接着证明对任一开集 $W\subseteq X$，层化映射 $C^p(W;A)\to\mathcal S_A^p(W)$ 满射。给定右侧截面 $s$，在覆盖 $U_\alpha\subseteq W$ 上选代表余链 $c_\alpha$。开子空间 $W$ 仍可度量，取从属于此覆盖的局部有限连续单位分解 $(\rho_\alpha)$。令 $W_\alpha=\{x\in W:\rho_\alpha(x)>0\}$，则 $\overline{W_\alpha}^{\,W}\subseteq U_\alpha$，这些闭包局部有限。 [《点集拓扑》定理 17.2 与 18.1](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/point-set-topology/18_partitions_of_unity_and_dugundji_extension.md)

对像落在某个 $W_\alpha$ 中的单纯形 $\sigma$，选一个这样的 $\alpha$，置 $c(\sigma)=c_\alpha(\sigma)$。其余单纯形取值零，再按自由基线性延拓。固定 $x\in W_\beta$。缩小 $x$ 的邻域，使它位于 $W_\beta$ 内，且只遇到有限多个包含 $x$ 的闭包 $\overline{W_\alpha}^{\,W}$。对于这些 $\alpha$，$x$ 属于 $U_\alpha$，且 $c_\alpha$ 与 $c_\beta$ 在 $x$ 的芽相同。再缩小一次，令这些代表都在同一邻域上等于 $c_\beta$。邻域内的单纯形总有 $W_\beta$ 可用，且任何被选择的指标都在上述有限族内。因此 $c$ 的芽与 $s$ 相同。由层的逐点判据，$c$ 代表 $s$。这个满射还给出松弛性：先把较小开集上的层截面提升为余链，再在较大开集新增的基单纯形上补零，所得余链的层化就是所需延拓。

最后考察 $C^\bullet(X;A)\to\Gamma(X,\mathcal S_A^\bullet)$ 的核。它由局部为零的余链组成。若 $c$ 为核中的闭元，可选覆盖 $\mathcal U$ 使 $c$ 在每个成员上的限制确为零。因此 $c$ 通过商链复形

$$
Q_*=C_*(X)/C_*^{\mathcal U}(X)
$$

因子化，其中 $C_*^{\mathcal U}(X)$ 由像包含在单个覆盖成员内的基单纯形生成。小链定理说明该子复形的包含诱导同调同构，所以 $Q_*$ 无环。各 $Q_p$ 仍是自由群，其基是尚未被除掉的单纯形。令 $B_p=\operatorname{im}(\partial:Q_{p+1}\to Q_p)$ 并置 $B_{-1}=0$。短正合列 $0\to B_p\to Q_p\to B_{p-1}\to0$ 从 $p=0$ 起依次分裂，因为右项已是投射群，分裂又使 $B_p$ 成为自由群的直和项而投射。因此 $\operatorname{Hom}_{\mathbb Z}(Q_*,A)$ 无环。在 $p>0$ 时，$c$ 可在此复形中取原像，拉回所得余链仍在核中。$p=0$ 时闭元已经为零。 [《代数拓扑》命题 6.2](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/algebraic-topology/06_relative_homology_and_excision.md)

层化映射逐次满射且核无环，故为拟同构。前两步说明 $\mathcal S_A^\bullet$ 是 $\underline A$ 的松弛分解，第七章的无环分解计算便给出所求同构。比较用的是层化映射本身，选余链代表只用于证明满射，所以它与系数同态及开集限制交换。$\square$

例如，开圆盘的每一点有可缩的开圆盘邻域，整个开圆盘也可缩。定理 8.5 给出 $H^0=A$，所有正次为零。正次数消失还适用于与开矩形同胚的区域。这就可用于第三十六章的切缝圆盘。

可缩邻域基的条件影响比较。取带实直线子空间拓扑的 $X=\{0\}\cup\{1/n:n\geq1\}$，并令 $A\ne0$。每条连接不同点的连通子集都不存在，因为可用两点之间一个不属于 $X$ 的数分离它们。所以每条 $1$ 单纯形都是常值路径，任意 $A$ 值函数都给奇异零次类。层化后得到的全局截面必须在 $0$ 附近恒定。例如，令 $f(0)=0$、$f(1/n)=a\ne0$，则 $f$ 给出一个奇异余链闭元，但它在 $0$ 的任何邻域上都不等于某个常值余链。它不能由增广的层 $\underline A$ 在 $0$ 处提供。这时即使在零次，也不能通过常值层的增广识别二者。

## 练习

<div data-mb-exercise="sh-8-1">

**练习 8.1.** 对两个开集 $V,W$ 覆盖 $U$，写出任意阿贝尔群层 $F$ 的增广 Čech 复形。若 $F$ 松弛，直接证明最后一个差映射满射。

</div>

<div data-mb-exercise="sh-8-2">

**练习 8.2.** 用正文的圆周两弧覆盖和系数群 $A$，计算所有 $H^n(S^1,\underline A)$。

</div>

<div data-mb-exercise="sh-8-3">

**练习 8.3.** 在第 8.4 节，更换第一、第二份实值角变量，分别加整数 $a,b$。计算交叠上的差如何变化，并求新类在余核中的值。

</div>

[本章解答](SOLUTIONS.md#第八章解答)
