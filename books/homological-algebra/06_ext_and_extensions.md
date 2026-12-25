# 第六章　Ext 与扩张

这两条短正合列有相同的首尾 $\mathbb Z/2$，一条的中项是 $\mathbb Z/2\oplus\mathbb Z/2$，另一条的中项是 $\mathbb Z/4$。中项的差异可以沿同一个自由满射来衡量。提升末项的生成元后，观察它的二倍在首项中是什么。改变提升只能在首项里加一个二倍元素，于是得到一个余类。这个余类是 $\operatorname{Ext}^1$ 的具体坐标。

## 6.1 两个变量的 Ext

固定含幺环 $R$。若 $P_\bullet\to A$ 是左 $R$-模的投射分解，定义

$$
\operatorname{Ext}^n_R(A,B)=H^n\operatorname{Hom}_R(P_\bullet,B).
$$

次数 $n$ 的上链微分为 $\alpha\mapsto\alpha d_{n+1}$。第五章命题 5.2 对反变的 $\operatorname{Hom}_R(-,B)$ 给出比较同构。关于 $A$ 的反变性来自提升后预复合，关于 $B$ 的共变性来自后复合。零次是 $\operatorname{Hom}_R(A,B)$，因为次数零的循环正好是 $P_0\to B$ 中消去 $\operatorname{im} d_1$ 的映射。

**命题 6.1（内射与投射两种算法）**　若 $B\to I^\bullet$ 是内射分解，则自然地

$$
\operatorname{Ext}^n_R(A,B)\cong H^n\operatorname{Hom}_R(A,I^\bullet).
$$

**证明**　把两份分解排在同一张表中，置

$$
D^{p,q}=\operatorname{Hom}_R(P_p,I^q),\qquad
a\varphi=\varphi d_{p+1},\qquad b\varphi=d_I^q\varphi.
$$

$a$ 提高 $p$，$b$ 提高 $q$，且 $ab=ba$。总复形在次数 $n$ 取 $p+q=n$ 的分量之和，微分在 $(p,q)$ 上取 $a+(-1)^p b$，两项混合复合因符号相反而相消。两端的增广分别给出上链映射

$$
\operatorname{Hom}_R(P_\bullet,B)\longrightarrow\operatorname{Tot}D
\longleftarrow\operatorname{Hom}_R(A,I^\bullet).
$$

左箭头由 $B\to I^0$ 将元素放入 $q=0$，其纵微分为零；右箭头由 $P_0\to A$ 放入 $p=0$，其横微分为零，其纵微分的总符号为正。两箭头均逐次单射。

左箭头的商由每列除去其 $q=0$ 处的增广像得到。各列正合，因为 $\operatorname{Hom}_R(P_p,-)$ 保持正合。对商总复形中的一个 $n$ 次循环，取最小的非零列指标 $p$。该分量被纵微分消去，因为它在下一总次数的同一列没有来自更小列的横微分项。若该分量在 $q=0$，纵正合性迫使它为零；若 $q>0$，可在前一纵次数找到原像，乘上 $(-1)^p$ 后取其总边界，消去当前列。新引入的项只在列 $p+1$。一条总对角线上只能这样消去有限次，故商总复形无环。右箭头的商各行正合，因为 $\operatorname{Hom}_R(-,I^q)$ 保持正合；从最小的非零行开始沿横微分取原像，消去行分量时新项只在下一行，同样得到商无环。所以两个箭头均为拟同构。

变动 $A,B$ 时，取比较定理给出的链级提升和延拓。预复合与后复合分别给出双复形映射，而且与两端增广交换。它们在两端的同调映射已与选择无关，故穿过总复形得到的同构也与选择无关。对 $B$ 的短正合列使用内射 Horseshoe，三个 $I^\bullet$ 逐次组成分裂列；固定 $P$ 后，两个增广端和总复形分别组成短正合列，且两条增广箭头都是短正合列的态射。第三章的连接态射自然性说明该比较同构保持第二变量的连接箭头。它在零次就是普通 Hom 的恒等，故也与第五章比较判据的同构一致。证毕。

第五章末的计算可以检验这个比较的符号。对 $P_1\xrightarrow{\times m}P_0$ 及 $I^0=\mathbb Q$、$I^1=\mathbb Q/\mathbb Z$，总次数一按 $\operatorname{Hom}(P_1,I^0)\oplus\operatorname{Hom}(P_0,I^1)$ 排列。投射分解算出的 $[1]_m$ 映到 $(1,0)$。总次数零的有理数 $1/m$ 的微分为 $(1,[1/m])$，故 $(1,0)$ 与 $(0,-[1/m])$ 同调。后一代表来自内射分解端的 $-[1/m]$，正是第五章用内射 Horseshoe 算出的连接像。两个坐标系因此给出同一个导出类。

第一、第二变量的短正合列均给出 Ext 长正合列。第一变量的箭头反向，例如 $0\to A'\to A\to A''\to0$ 给出

$$
\cdots\to\operatorname{Ext}^n_R(A'',B)\to\operatorname{Ext}^n_R(A,B)
\to\operatorname{Ext}^n_R(A',B)\to\operatorname{Ext}^{n+1}_R(A'',B)\to\cdots.
$$

此列由投射 Horseshoe 分解后取反变 Hom 得到。第二变量的箭头同向，使用命题 6.1 与内射 Horseshoe，或固定投射分解逐次取 Hom 后使用同调长正合列。若 $0\to K\to P\to A\to0$ 中 $P$ 投射，则 $\operatorname{Ext}^{n+1}_R(A,B)\cong\operatorname{Ext}^n_R(K,B)$ 对 $n\ge1$ 成立，且

$$
\operatorname{Ext}^1_R(A,B)
\cong\operatorname{coker}\big(\operatorname{Hom}_R(P,B)\to\operatorname{Hom}_R(K,B)\big).
$$

两个结论都由长正合列与 $\operatorname{Ext}^{>0}_R(P,B)=0$ 得到。

## 6.2 余同态怎样给出一个扩张

固定一个投射满射 $P\to A$，核为 $i:K\to P$。称短正合列 $0\to B\xrightarrow{j}E\xrightarrow{q}A\to0$ 为 $A$ 被 $B$ 的扩张。等价关系由保持两端恒等的交换态射给出，此态射由短五引理必为同构。

**定理 6.2（扩张类）**　$\operatorname{Ext}^1_R(A,B)$ 与这些扩张的等价类自然对应。零类为分裂扩张，Ext 加法对应 Baer 和。

**证明**　由投射性取 $\ell:P\to E$ 提升 $P\to A$，沿 $j$ 写 $\ell i=j h$，得 $h:K\to B$。改变提升时，两个 $\ell$ 的差经过 $j$，故两个 $h$ 的差来自 $P\to B$ 的限制。

反过来，对 $h:K\to B$ 构造

$$
E_h=(B\oplus P)\big/\{(h(k),-i(k)):k\in K\}.
$$

$B$ 进第一因子后仍单射，因为关系中的第二分量为零时 $k=0$。送 $[b,p]$ 到 $p$ 的 $A$ 中像给出满射，落入核的类可用关系移到 $B$，故得到短正合列。若 $h'=h+t i$，则 $[b,p]\mapsto[b-t(p),p]$ 把关系送到对应的关系，并给出两头恒等的同构。对于原扩张，映射 $[b,p]\mapsto j(b)+\ell(p)$ 也给出交换态射，由短五引理为同构。因此两种构造互逆。取 $h=0$ 时，商就是 $B\oplus A$，给出零类。

Baer 和先对两条扩张取直和，沿 $A\to A\oplus A$ 的对角箭头拉回，再沿 $B\oplus B\to B$ 的加法箭头推出。具体地，第一次得到的中项由满足 $q_1(e_1)=q_2(e_2)$ 的对组成，首项嵌入为 $(b_1,b_2)\mapsto(j_1b_1,j_2b_2)$。将两份提升配成 $p\mapsto(\ell_1(p),\ell_2(p))$，它在 $K$ 上的值由 $(h_1,h_2)$ 给出。第二次推出在关系中把首项坐标 $(b_1,b_2)$ 换为 $b_1+b_2$，所以新限制为 $h_1+h_2$。分别沿 $A$ 上态射拉回和沿 $B$ 上态射推出，同样的提升构造给出两变量的自然性。证毕。

**例 6.1（一次 Baer 和改变中项）**　取 $A=B=\mathbb Z/4$，并令 $P=\mathbb Z\to A$ 为模四约化。$K=4\mathbb Z$，从 $P$ 延拓的同态在 $4$ 上取零，所以扩张类用 $h(4)=[r]_4$ 参数化。若 $e$ 是首项生成元，$p$ 是末项生成元的提升，则中项由 $4e=0$、$4p=r e$ 呈示。$r=1$ 时可消去 $e=4p$，得到阶十六循环群。将这个扩张与自身作 Baer 和得到 $r=2$，此时置 $e'=e-2p$，关系改写为 $2e'=0$、$8p=0$，故中项为 $\mathbb Z/2\oplus\mathbb Z/8$。再将 $r=2$ 的扩张加两次得到 $r=0$，中项变成分裂的 $\mathbb Z/4\oplus\mathbb Z/4$。

## 6.3 更长扩张与拼接

对 $n\ge1$，一条 $n$ 重扩张是正合列

$$
0\to B\to E_{n-1}\to E_{n-2}\to\cdots\to E_0\to A\to0.
$$

等价关系取由所有在两端为恒等的链图生成的等价关系。图的中间态射无需为同构。把 $P_\bullet\to A$ 的 $n$ 次关系模记为 $\Omega^n A=\ker(P_{n-1}\to P_{n-2})$，其中 $P_{-1}=A$。由于 $P_n\to\Omega^n A$ 的核是 $\operatorname{im}d_{n+1}$，每个 $\operatorname{Hom}(P_n,B)$ 中的 $n$ 次循环都通过 $\Omega^n A$，每个边界对应于某个 $P_{n-1}\to B$ 的限制。

**命题 6.3**　以上 $n$ 重扩张的等价类与 $\operatorname{Ext}^n_R(A,B)$ 对应。将两条扩张在共同端点处拼接，给出 Yoneda 复合。

**证明**　从给定扩张的右头开始逐项提升 $P_j\to E_j$，$0\le j\le n-1$。每一步都利用 $E_j$ 到下一个核的满射。最后把 $P_{n-1}\to E_{n-1}$ 限制到 $\Omega^n A$，即得到 $\Omega^n A\to B$。

若更换提升，记逐次的差为 $w_j:P_j\to E_j$，扩张的箭头为 $r_j:E_j\to E_{j-1}$，这里 $E_{-1}=A$。置 $h_{-1}=0$。在 $j\le n-2$，已知较低次的同伦关系时，

$$
r_j(w_j-h_{j-1}d_j)=w_{j-1}d_j-r_jh_{j-1}d_j=0.
$$

对 $j=0$ 直接使用两次提升均与增广相容。因 $r_{j+1}$ 满射到 $\ker r_j$ 而 $P_j$ 投射，可以选 $h_j:P_j\to E_{j+1}$ 使 $w_j=r_{j+1}h_j+h_{j-1}d_j$。到最高次数 $j=n-1$，同一消去关系说明 $w_{n-1}-h_{n-2}d_{n-1}$ 经过 $B\hookrightarrow E_{n-1}$。将这个分解限制到 $\Omega^n A=\ker d_{n-1}$，第二项消失，所以两个循环相差从 $P_{n-1}\to B$ 得到的限制。扩张之间的交换链图把提升送到一组新的提升，所以这个类对生成等价关系的每个链图均保持。

反过来，给定 $\Omega^n A\to B$，将截断的投射分解从左端沿此映射推出。顶端一项按定理 6.2 的直和商公式得到，下面各项为 $P_{n-2},\ldots,P_0$。顶端商到下一项的像仍为原来的核，正合性由该公式和截断分解的正合性得到。改变 $\Omega^n A\to B$ 一个从 $P_{n-1}$ 延拓的态射，用定理 6.2 的坐标变换给出等价扩张。对任意原扩张，之前选出的提升使其截断推出列映到原扩张，端点为恒等。于是构造互逆。

沿 $A'\to A$ 拉回扩张时，用比较定理把 $A'$ 的投射分解先映到 $A$ 的投射分解，再使用已经选好的提升。次数零的提升与 $P'_0\to A'$ 配对进入拉回，较高次数沿原来的提升复合。得到的关系模同态就是原来的 $\Omega^n A\to B$ 与 $\Omega^n A'\to\Omega^n A$ 的复合。沿 $B\to B'$ 推出扩张时，该关系模同态与 $B\to B'$ 后合成。这给出两变量自然性。用两份提升的直和及端点的对角、加法，和定理 6.2 一样得到此对应下的加法公式。

设 $\xi$ 表示 $A$ 被 $B$ 的 $n$ 重扩张，$\eta$ 表示 $B$ 被 $D$ 的 $r$ 重扩张。把 $\eta$ 末项上方的满射到 $B$ 的箭头，与 $\xi$ 中 $B$ 的包含复合，删去两个重复端项，就得到 $A$ 被 $D$ 的 $n+r$ 重扩张。在接缝处正合，原因是其中的满射与单射分别保留了原来的像与核。对拼接前的交换链图可在未改变的一侧取恒等，故所得复合不依赖代表。拼接的结合性给出

$$
\operatorname{Ext}^r_R(B,D)\times\operatorname{Ext}^n_R(A,B)
\longrightarrow\operatorname{Ext}^{r+n}_R(A,D).
$$

零次取同态，在右端以拉回表示，在左端以推出表示。对共同端点处的态射 $t:B\to B'$，有交换公式 $(t^*\eta)\xi=\eta(t_*\xi)$，其中 $\eta$ 的末项是 $B'$。比较两个拼接列，在左半使用拉回到原列的箭头，在右半使用原列到推出的箭头。接缝的两个方块分别由拉回和推出的交换关系给出，故这是端点为恒等的扩张态射。外端点上的拉回或推出直接与拼接交换。

从这个交换公式和同调的直和分解得到双线性。具体地，令 $\nabla$ 为加法箭头，$\Delta$ 为对角箭头。$(\nabla_B)^*\eta$ 与 $(\nabla_D)_*(\eta\oplus\eta)$ 在 $B\oplus B$ 的两个直和项上都限制为 $\eta$，所以是同一类。将此代入 $\eta\,(\nabla_B)_*\Delta_A^*(\xi\oplus\xi')$，得到 $(\nabla_D)_*\Delta_A^*((\eta\xi)\oplus(\eta\xi'))$，即 $\eta\xi+\eta\xi'$。另一变量用 $(\Delta_B)_*\xi=\Delta_A^*(\xi\oplus\xi)$ 作同样的替换，这个等式可以在 $B\oplus B$ 的两个投影后核对。

若左侧扩张是一条短正合列 $0\to D\xrightarrow{i}E\xrightarrow{q}B\to0$，则此复合可直接由第二变量的连接态射计算。给定右侧扩张的提升 $P_{n-1}\to E_{n-1}$，它与 $d_n$ 复合后经过原首项 $B$，给出循环 $\alpha:P_n\to B$。在拼接后的扩张中，第 $n$ 次对象是 $E$，向下的箭头为 $E\xrightarrow q B\hookrightarrow E_{n-1}$。故最高一项提升正是沿 $q$ 提升所得的 $\widetilde\alpha:P_n\to E$。由 $q\widetilde\alpha d_{n+1}=\alpha d_{n+1}=0$，$\widetilde\alpha d_{n+1}$ 唯一经过 $i$。这个到 $D$ 的因子既是拼接后的循环，也是上同调连接态射的代表。证毕。

## 6.4 用两种分解看见扩张类

以 $P(m)$ 作为 $\mathbb Z/m$ 的投射分解，应用 $\operatorname{Hom}_{\mathbb Z}(-,B)$ 得到 $B\xrightarrow{\times m}B$ 放在次数 $0,1$。因此

$$
\operatorname{Hom}_{\mathbb Z}(\mathbb Z/m,B)=B[m],\qquad
\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/m,B)=B/mB,\qquad
\operatorname{Ext}^{n\ge2}_{\mathbb Z}(\mathbb Z/m,B)=0.
$$

在 $0\to\mathbb Z/2\to\mathbb Z/4\to\mathbb Z/2\to0$ 中，取 $[1]_4$ 为末项生成元的提升。它的二倍是首项生成元的像，所以扩张为 $B/2B$ 中的非零元素。在直和扩张中，取末项生成元在第二因子的提升，其二倍为零，得到零类。

更高次数可以在 $R=k[\epsilon]/(\epsilon^2)$ 上出现。$k=R/(\epsilon)$ 有由乘 $\epsilon$ 构成的周期自由分解，正合性来自 $\ker(\times\epsilon)=\epsilon R=\operatorname{im}(\times\epsilon)$。对它取 $\operatorname{Hom}_R(-,k)$ 后，微分为零。短正合列 $0\to k\to R\to k\to0$ 中左箭头送 $1$ 到 $\epsilon$，其拼接 $n$ 次所得扩张正是周期分解的截断，其中最高关系模 $\epsilon R$ 到 $k$ 的映射送 $\epsilon$ 到 $1$。故这个一次类的每个正次幂均非零。

## 6.5 哪一次 Ext 能判定分解已经够长

两项自由分解算出了 $\mathbb Z/m$ 的全部 Ext。反过来，即使手头只有一条还在继续的分解，有时也能用 Ext 判定第几次关系模已经投射，因而可以在那里结束。

对左 $R$-模 $M$，定义投射维数 $\operatorname{pd}_R M$ 为使 $M$ 存在长度至多 $d$ 的投射分解的最小整数 $d\ge0$。这里长度至多 $d$ 指各 $P_j$ 在 $j>d$ 时为零。内射维数 $\operatorname{id}_R M$ 用同样的长度约定取内射分解中的最小 $d$。若相应的有限分解不存在，维数记为 $\infty$。零模可用只含零模的分解，两个维数都取 $0$。

**命题 6.4（用一个正次数检验分解长度）。** 对任意左 $R$-模 $M$ 和整数 $d\ge0$，

$$
\begin{aligned}
\operatorname{pd}_R M\le d
&\iff \operatorname{Ext}^{d+1}_R(M,B)=0\quad\text{对每个左模 }B,\\
\operatorname{id}_R M\le d
&\iff \operatorname{Ext}^{d+1}_R(A,M)=0\quad\text{对每个左模 }A.
\end{aligned}
$$

**证明。** 长度至多 $d$ 的相应分解取 Hom 后在高于 $d$ 的次数为零，所以给出两个正向推论。

对于第一条的逆向，固定任意投射分解，沿它写出 $K_0=M$ 和短正合列 $0\to K_{i+1}\to P_i\to K_i\to0$。由第 6.1 节的长正合列，逐次得到

$$
\operatorname{Ext}^{d+1}_R(M,B)\cong\operatorname{Ext}^1_R(K_d,B).
$$

当 $d=0$ 时这就是恒等。取 $B=K_{d+1}$，原分解中的扩张 $0\to K_{d+1}\to P_d\to K_d\to0$ 所在的 Ext 群为零。由定理 6.2，这个扩张分裂，故 $K_d$ 是投射模 $P_d$ 的直和项，因而投射。将分解截为 $0\to K_d\to P_{d-1}\to\cdots\to P_0\to M\to0$ 即可。若 $d=0$，直接以 $K_0=M$ 作零次分解。

对于第二条的逆向，固定任意内射分解，写 $C_0=M$ 和 $0\to C_i\to I^i\to C_{i+1}\to0$。第二变量的长正合列给出 $\operatorname{Ext}^{j+1}_R(A,C_i)\cong\operatorname{Ext}^{j}_R(A,C_{i+1})$，其中 $j\ge1$，因为两侧相邻的正次 $\operatorname{Ext}_R(A,I^i)$ 项为零。重复后得到 $\operatorname{Ext}^{d+1}_R(A,M)\cong\operatorname{Ext}^1_R(A,C_d)$，在 $d=0$ 时仍是恒等。取 $A=C_{d+1}$，则 $0\to C_d\to I^d\to C_{d+1}\to0$ 分裂，故 $C_d$ 内射。用它作为最后一个内射项得到长度至多 $d$ 的分解，$d=0$ 时由 $C_0=M$ 内射直接得到。证毕。

例如 $R=k[\epsilon]/(\epsilon^2)$、$k=R/(\epsilon)$ 的前述计算给出 $\operatorname{Ext}^n_R(k,k)\cong k$ 对每个 $n\ge0$ 成立，故 $k$ 的投射维数与内射维数均为 $\infty$。练习 6.3 中 $\operatorname{Ext}^{>0}_R(k,R)$ 却全为零。同一个源换不同的系数就有这两种结果，因此判定分解长度时要检验所有系数。

把左模的投射维数取上确界，得到环的**左全局维数** $\operatorname{l.gl.dim}R$。由命题 6.4，投射维数的上确界与内射维数的上确界均以满足下述条件的最小 $d\ge0$ 为值：对所有左模 $A,B$ 有 $\operatorname{Ext}^{d+1}_R(A,B)=0$。若没有这样的有限 $d$，两个上确界都为 $\infty$。右全局维数用右模定义，判据应用于 $R^{\mathrm{op}}$。后文用[局部环的最小自由分解](40_local_minimal_free_resolutions_and_betti_numbers.md)把有限生成模的长度变为剩余域上的可算数据。可对读 [Weibel, An Introduction to Homological Algebra, §4.1, Theorem 4.1.2](https://math.mit.edu/~hrm/palestine/weibel/04-homological_dimension.pdf#page=1)。

## 练习

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ha-ext-1">

**练习 6.1**　计算 $\operatorname{Hom}_{\mathbb Z}(\mathbb Z/6,\mathbb Z/9)$ 和 $\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/6,\mathbb Z/9)$，并用推出构造写出后者由 $[1]_9$ 所代表的一个扩张的有限生成呈示。

</div>

<div data-mb-exercise="ha-ext-2">

**练习 6.2**　在 $0\to\mathbb Z\xrightarrow{\times m}\mathbb Z\to\mathbb Z/m\to0$ 上应用 $\operatorname{Hom}_{\mathbb Z}(\mathbb Z/m,-)$。用上链复形的连接公式求 $\operatorname{Hom}(\mathbb Z/m,\mathbb Z/m)\to\operatorname{Ext}^1(\mathbb Z/m,\mathbb Z)$ 在恒等映射上的值。

</div>

<div data-mb-exercise="ha-ext-3">

**练习 6.3**　在 $R=k[\epsilon]/(\epsilon^2)$ 上证明 $\operatorname{Ext}^n_R(k,R)=0$ 对 $n>0$ 成立，并求 $\operatorname{Hom}_R(k,R)$。

</div>

<div data-mb-exercise="ha-ext-dimension-integers">

**练习 6.4**　设 $m\ge2$。分别给出 $\mathbb Z/m$ 的一阶投射分解与一阶内射分解，再用同一个 Ext 群证明二者的长度最小。

</div>

<div data-mb-exercise="ha-ext-dimension-short-exact">

**练习 6.5**　设 $0\to L\to M\to N\to0$ 为左 $R$-模的短正合列，$d\ge0$。证明当 $\operatorname{pd}_R L,\operatorname{pd}_R N\le d$ 时，$\operatorname{pd}_R M\le d$。构造一个 $L,M$ 都投射而 $N$ 的投射维数为 $1$ 的例子。

</div>
