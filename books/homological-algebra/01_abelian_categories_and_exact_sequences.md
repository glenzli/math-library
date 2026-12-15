# 第一章　阿贝尔范畴与正合列

在整数模的正合列

$$
0\longrightarrow\mathbb Z\xrightarrow{\times 2}\mathbb Z
\xrightarrow{q}\mathbb Z/2\longrightarrow0
$$

中，$q$ 把偶数送到零。让三项分别再乘以二，在两份 $\mathbb Z$ 上仍是单射，在 $\mathbb Z/2$ 上则为零。末项的核可以送到首项乘二映射的余核。取 $\mathbb Z/2$ 中的 $[1]$，抬到整数 $1$，乘以二得 $2$，再沿左边的乘二映射回到 $1$。这个过程给出了首项余核中的 $[1]$。要把这一步变成证明，需要说明选择整数代表元的影响，还需要写出它与其余核、余核之间的正合关系。

## 1.1 从子模到商模

固定含幺环 $R$，先在单位左 $R$-模的范畴中计算。对模同态 $f:M\to N$，记

$$
\ker f=\{x\in M\mid f(x)=0\},\qquad
\operatorname{im} f=f(M),\qquad
\operatorname{coker} f=N/f(M).
$$

核带有包含映射，余核带有商映射。送入 $M$ 且被 $f$ 消去的同态唯一经过 $\ker f$。从 $N$ 出发且在 $f(M)$ 上为零的同态唯一经过 $\operatorname{coker} f$，因为它在同一个陪集上取值相同。余像 $\operatorname{coim} f$ 是 $M/\ker f$。映射 $[x]\mapsto f(x)$ 从余像到像良定义，核为零，且满射到 $f(M)$，所以给出典范同构。

**定义 1.1（正合性）**　模同态列在相邻两个箭头 $A\xrightarrow{i}B\xrightarrow{p}C$ 之间的 $B$ 处正合，若 $\operatorname{im}i=\ker p$。列在每一处具有左右相邻箭头的项上都正合时称为正合列。短正合列写成

$$
0\longrightarrow A\xrightarrow{i}B\xrightarrow{p}C\longrightarrow0.
$$

两端的零模使这个式子同时要求 $i$ 单射、$p$ 满射。中间的正合性把 $A$ 通过 $i$ 识别为 $\ker p$，再把 $C$ 通过 $p$ 识别为 $B/i(A)$。若 $A$ 或 $C$ 为零，这些条件仍适用。

开头的模列中，乘二映射单射，$q$ 满射，$\ker q=2\mathbb Z$ 恰为乘二映射的像。这个例子使用了核与余核的泛性质，也使用了像和余像之间的典范同构，因而可以据此确定抽象范畴中需要哪些公理。

## 1.2 将核与像写成带箭头的对象

设 $\mathcal A$ 是局部小的加性范畴。这里的加性指每个 Hom 集 $\mathcal A(X,Y)$ 是阿贝尔群，复合对两个变量分别可加，并且存在零对象与有限双积。双积 $X\oplus Y$ 同时是积和余积。同一因子的包含与投影复合为恒等，不同因子的包含与投影复合为零。零对象记为 $0$，记 $0:X\to Y$ 为相应 Hom 群的零态射。单态射可左消去，满态射可右消去。

**定义 1.2（核与余核）**　给定 $f:X\to Y$，核是满足 $fk=0$ 的箭头 $k:K\to X$，每个满足 $fu=0$ 的 $u:T\to X$ 都唯一经过 $k$。余核是满足 $qf=0$ 的箭头 $q:Y\to Q$，每个满足 $vf=0$ 的 $v:Y\to T$ 都唯一经过 $q$。相应对象记作 $\ker f$ 和 $\operatorname{coker}f$。

核箭头为单态射。若 $ka=kb$，则 $a,b$ 都是同一个态射经 $k$ 的分解，唯一性给出 $a=b$。余核箭头为满态射，因为 $aq=bq$ 意味着 $a,b$ 都是同一个态射经 $q$ 的分解。两组泛性质还分别保证核与余核在保留其结构箭头的同构意义下唯一。

若 $\mathcal A$ 中的每个箭头都有核和余核，则像箭头取为 $i_f:\operatorname{im}f\to Y$，即 $q_f:Y\to\operatorname{coker}f$ 的核。余像箭头是 $X\to\operatorname{coim}f$，即 $f$ 的核箭头的余核。由 $q_ff=0$，$f$ 唯一经过 $i_f$。该分解消去 $f$ 的核，因为 $i_f$ 为单态射。它再唯一经过余像箭头，给出典范态射

$$
\operatorname{coim}f\longrightarrow\operatorname{im}f.
$$

**定义 1.3（阿贝尔范畴）**　加性范畴 $\mathcal A$ 称为阿贝尔范畴，若每个态射都有核和余核，且以上典范态射对每个 $f$ 都是同构。

模的 Hom 集逐点相加，二元直和给出双积。第 1.1 节的核、商和典范同构因此验证了左 $R$-模范畴是阿贝尔范畴。一般的阿贝尔范畴中，$f$ 具有分解

$$
X\xrightarrow{p_f}\operatorname{im}f\xrightarrow{i_f}Y.
$$

这里 $p_f$ 是余像箭头与典范同构的复合，因而是 $f$ 的核箭头的余核，特别是满态射。

**例 1.1（同一个箭头图中的两个核）**　取对象为一支模同态 $a:M_0\to M_1$，态射为交换方块。这一范畴的核在两个顶点分别取。对交换方块 $(f_0,f_1):a\to b$，若 $u\in\ker f_0$，有 $f_1(a(u))=b(f_0(u))=0$，所以 $a$ 限制为 $\ker f_0\to\ker f_1$。任意映入 $a$ 且被方块消去的交换图，在各顶点唯一经过核，所得两支因子仍交换，因为与目标核的包含复合后相等。余核也在两个顶点分别取，连接箭头由 $b(\operatorname{im}f_0)\subseteq\operatorname{im}f_1$ 下降；任意消去原方块的映射唯一经过这两个商，并可沿满的商映射消去来验证因子仍交换。双积也逐顶点取。余像到像的典范映射逐顶点是模的同构，它的逆组成交换方块，因此这也是阿贝尔范畴。

例如取 $a:\mathbb Z\to\mathbb Z/2$ 为约化，两端都乘二定义 $a$ 的端态射。它的核对象是 $0\to\mathbb Z/2$，像对象是 $2\mathbb Z\to0$。余核对象的两项均为 $\mathbb Z/2$，连接箭头由 $a$ 下降，送 $[1]$ 到 $[1]$，所以是恒等。这一例中余核的连接箭头是由原图的交换关系确定的。

**命题 1.4**　在阿贝尔范畴中，态射 $f$ 为单态射当且仅当 $\ker f$ 为零对象，为满态射当且仅当 $\operatorname{coker} f$ 为零对象。每个单态射都是其余核的核，每个满态射都是其核的余核。同时为单态射和满态射的态射为同构。

**证明**　若 $f$ 为单态射，则 $fu=0$ 只可能在 $u=0$ 时成立，所以 $0\to X$ 具有核的泛性质。反之，若核对象为零，则 $fu=fv$ 给出 $f(u-v)=0$，故 $u-v=0$。对偶地，若 $f$ 为满态射，则 $Y\to0$ 具有余核的泛性质。若余核对象为零，$uf=vf$ 就给出 $u-v=0$。

当 $\ker f=0$ 时，余像箭头是同构，所以 $p_f$ 是同构。此时 $f=i_fp_f$ 具有 $i_f$ 的核泛性质。当 $\operatorname{coker}f=0$ 时，$i_f$ 是同构，所以 $f$ 具有 $p_f$ 的余核泛性质。两种条件同时成立时，$f$ 的两个因子均为同构。证毕。

**定义 1.5（阿贝尔范畴中的正合列）**　设 $A\xrightarrow{i}B\xrightarrow{p}C$ 满足 $pi=0$。这时像箭头 $i_i:\operatorname{im}i\to B$ 经过 $p$ 的核箭头，因为 $p_i$ 为满态射且 $p i_i p_i=0$。若这个分解 $\operatorname{im}i\to\ker p$ 为同构，则称列在 $B$ 处正合。

由命题 1.4，短正合列中的 $i$ 是 $p$ 的核，$p$ 是 $i$ 的余核。于是同一条列既描述哪些态射会被 $p$ 消去，也描述哪些态射可以通过 $p$ 下降。

## 1.3 提升与短五引理

在模范畴中，沿满射提升给定元素只需选一个原像。一般阿贝尔范畴保留的是满态射的消去性质。对一个测试态射，可以先把测试对象换成满态射的定义域，再得到所需提升。

**引理 1.6（沿满态射换基）**　给定满态射 $p:E\to Y$ 与任意态射 $x:T\to Y$，拉回 $P=E\times_YT$ 存在，投影 $P\to T$ 为满态射。

**证明**　取 $(p,-x):E\oplus T\to Y$ 的核。将其核箭头与两个投影复合，从核和双积的泛性质便得到拉回的泛性质。令 $e:P\to T$ 为第二个投影。$(p,-x)$ 限制到 $E$ 为 $p$，所以 $(p,-x)$ 是满态射，并由命题 1.4 可知它是其核的余核。

若 $h:T\to W$ 满足 $he=0$，则 $h\operatorname{pr}_T:E\oplus T\to W$ 消去上述核，故可写为 $\lambda(p,-x)$，其中 $\lambda:Y\to W$。在 $E$ 上限制给出 $\lambda p=0$，故 $\lambda=0$。再限制到 $T$ 得 $h=0$。将此应用于两个态射之差便得 $e$ 为满态射。证毕。

拉回一条短正合列 $0\to A\to E\xrightarrow{p}Y\to0$ 的末项，得到 $0\to A\to E\times_Y T\to T\to0$。后一箭头的满性由引理 1.6 给出，其核由 $p$ 的核与到 $T$ 的零箭头配对得到。对偶地，沿 $a:A\to S$ 推出一条短正合列的首项，得到 $0\to S\to E\amalg_A S\to Y\to0$。若原包含为 $i:A\to E$，中项可取 $(i,-a):A\to E\oplus S$ 的余核。这些构造允许分别改变短正合列的两个端项，第六章将用它们比较扩张。

**引理 1.7（检测像）**　设 $f:X\to Y$。态射 $x:T\to Y$ 经过 $\operatorname{im}f$ 当且仅当存在满态射 $e:T'\to T$ 和态射 $y:T'\to X$，使 $xe=fy$。

**证明**　若 $x$ 经过像，沿分解 $T\to\operatorname{im}f$ 拉回 $p_f:X\to\operatorname{im}f$，引理 1.6 给出所需的 $e$ 和 $y$。反之，$q_fxe=q_ffy=0$，消去满态射 $e$ 得 $q_fx=0$，再使用 $i_f$ 的核泛性质。证毕。

特别地，若 $gf=0$，要检查在 $Y$ 处正合，可以取被 $g$ 消去的任意测试态射 $x:T\to Y$，找出满态射 $e$ 与 $y$ 使 $xe=fy$。将这一性质用于 $x=\ker(g)\to Y$ 即给出核到像的分解。两方向的分解互为逆，由各自到 $Y$ 的单态射消去可见。下面连续使用几次提升时，已经得到的箭头一律与新定义域到旧定义域的满态射复合，满态射的复合仍为满态射。

**定理 1.8（短五引理）**　设 $0\to A\xrightarrow{i}B\xrightarrow{p}C\to0$ 和 $0\to A'\xrightarrow{i'}B'\xrightarrow{p'}C'\to0$ 是阿贝尔范畴中的短正合列。设竖直箭头 $u:A\to A'$、$v:B\to B'$、$w:C\to C'$ 满足 $vi=i'u$ 与 $p'v=wp$。若 $u,w$ 为同构，则 $v$ 为同构。

**证明**　设 $b:T\to B$ 满足 $vb=0$。由 $wpb=p'vb=0$ 和 $w$ 为单态射，得 $pb=0$，故 $b=ia$。再由 $i'ua=vb=0$ 和 $i'u$ 为单态射得 $a=0$。这是 $v$ 为单态射的判据。

给定 $b':T\to B'$，引理 1.6 将 $w^{-1}p'b'$ 沿 $p$ 提升。换基后写提升为 $b$，则

$$
p'(b'-vb)=p'b'-wpb=0.
$$

由下行的正合性，$b'-vb=i'a'$，所以 $v(b+iu^{-1}a')=b'$。引理 1.7 表明每个测试态射经过 $\operatorname{im}v$。取测试态射 $1_{B'}$ 得 $i_v$ 有右逆，故为同构，因而 $v$ 为满态射。命题 1.4 给出 $v$ 为同构。证毕。

## 1.4 跨过两行的连接态射

沿用定理 1.8 的交换图与短正合行，现允许 $u,v,w$ 为任意态射。对 $f=u,v,w$，写 $K_f=\ker f$、$Q_f=\operatorname{coker} f$，核箭头写成 $\kappa_f$，余核箭头写成 $q_f$。交换性给出 $i_K:K_u\to K_v$ 与 $p_K:K_v\to K_w$，例如 $v i\kappa_u=i' u\kappa_u=0$，所以 $i\kappa_u=\kappa_v i_K$。同样，$q_v i'$ 消去 $u$，$q_w p'$ 消去 $v$，因此有 $i_Q:Q_u\to Q_v$ 与 $p_Q:Q_v\to Q_w$。

**定理 1.9（蛇引理）**　上述交换图具有自然的连接态射 $\delta:K_w\to Q_u$，使下列列正合。

$$
0\longrightarrow K_u\xrightarrow{i_K}K_v\xrightarrow{p_K}K_w
\xrightarrow{\delta}Q_u\xrightarrow{i_Q}Q_v\xrightarrow{p_Q}Q_w
\longrightarrow0.
$$

**证明**　取 $P=B\times_C K_w$，其投影记为 $j:P\to B$ 与 $r:P\to K_w$。由引理 1.6，$r$ 为满态射。因为

$$
p'v j=wpj=w\kappa_w r=0,
$$

存在唯一 $s:P\to A'$ 使 $i's=vj$。设 $k:\ker r\to P$ 为核箭头。由 $p j k=\kappa_w r k=0$ 得 $j k=i t$，其中 $t:\ker r\to A$。因此 $i's k=v i t=i' u t$，所以 $s k=u t$。由 $q_u s k=0$，而 $r$ 是 $k$ 的余核，存在唯一 $\delta$ 使

$$
\delta r=q_u s.
$$

在模范畴中，给定 $x\in K_w$，取 $b_0\in B$ 使 $p(b_0)=x$，再写 $v(b_0)=i'(a'_0)$。公式就是 $\delta(x)=[a'_0]$。换一个提升时，两个 $b_0$ 相差 $i(a_0)$，所以两个 $a'_0$ 相差 $u(a_0)$。一般范畴中使用引理 1.6 给出的满态射便可执行同样两步，等式 $\delta r=q_us$ 记录了结果。

以下检查每一处正合性。叙述中使用测试态射，提升所需的满态射和所得等式均按第 1.3 节的约定复合。

1. **首尾。** $\kappa_v i_K=i\kappa_u$ 为单态射，所以 $i_K$ 为单态射。$p_Qq_v=q_wp'$ 为满态射，所以 $p_Q$ 为满态射。
2. **在 $K_v$。** $\kappa_w p_K i_K=pi\kappa_u=0$，故 $p_K i_K=0$。若 $x:T\to K_v$ 且 $p_Kx=0$，则 $\kappa_vx=ia_0$，因为 $p\kappa_vx=0$。由 $i'u a_0=v\kappa_vx=0$ 得 $u a_0=0$，所以 $a_0$ 经过 $K_u$，$x$ 随之经过 $i_K$。
3. **在 $K_w$。** $(\kappa_v,p_K)$ 给出一个 $K_v\to P$ 的态射，它与 $s$ 的复合为零，因为 $v\kappa_v=0$。因此 $\delta p_K=0$。若 $x:T\to K_w$ 且 $\delta x=0$，先沿 $p$ 提升 $\kappa_w x$ 得 $b_0$，再写 $v b_0=i'a'_0$。由 $q_u a'_0=0$ 和引理 1.7，进一步换基可使 $a'_0=u a_0$。于是 $v(b_0-ia_0)=0$ 而 $p(b_0-ia_0)=\kappa_w x$，从而 $x$ 在换基后经过 $p_K$。
4. **在 $Q_u$。** $i_Q\delta r=i_Qq_u s=q_v i's=q_v vj=0$，消去 $r$ 得 $i_Q\delta=0$。若 $x:T\to Q_u$ 且 $i_Qx=0$，沿 $q_u$ 换基得到代表 $a'_0$。由 $q_v i'a'_0=0$，进一步换基可写 $i'a'_0=v b_0$。因为 $wp b_0=p'i'a'_0=0$，$p b_0$ 经过 $K_w$，写成 $\kappa_w y$，连接公式给出 $\delta y=[a'_0]=x$，其中 $[a'_0]=q_u a'_0$。
5. **在 $Q_v$。** $p_Q i_Q q_u=q_w p'i'=0$，故 $p_Q i_Q=0$。若 $x:T\to Q_v$ 且 $p_Qx=0$，沿 $q_v$ 换基得到代表 $b'_0$。由 $q_w p'b'_0=0$，进一步换基可写 $p'b'_0=w c_0$，再沿 $p$ 提升 $c_0$ 得 $b_0$。于是 $b'_0-vb_0=i'a'_0$，因为左侧被 $p'$ 消去。取余核得 $x=i_Q q_u a'_0$。

步骤 2 直接给出核经过像的分解。步骤 3 至 5 的换基等式由引理 1.7 给出所需的同一结论。步骤 1 给出两端的正合性。

为核对自然性，用波浪号标记另一张图的数据。设两张图之间有六个分别对应于各顶点的态射，各水平、竖直面均交换。记 $t_{A'}:A'\to\widetilde A'$ 为下行首项的态射，记诱导的核、余核态射为 $t_K:K_w\to K_{\widetilde w}$、$t_Q:Q_u\to Q_{\widetilde u}$。拉回的泛性质给出 $\lambda:P\to\widetilde P$，满足 $\widetilde r\lambda=t_Kr$。由定义 $\widetilde i'\widetilde s\lambda=\widetilde v\widetilde j\lambda$，右端通过交换关系等于 $t_{B'} vj=\widetilde i't_{A'}s$，这里 $t_{B'}:B'\to\widetilde B'$。消去 $\widetilde i'$ 得 $\widetilde s\lambda=t_{A'}s$。因此

$$
\widetilde\delta\, t_Kr
=\widetilde\delta\,\widetilde r\lambda
=q_{\widetilde u}\widetilde s\lambda
=q_{\widetilde u}t_{A'}s
=t_Qq_us
=t_Q\delta r.
$$

消去满态射 $r$ 得 $\widetilde\delta\,t_K=t_Q\delta$。证毕。

## 1.5 在整数模中算出连接态射

回到卷首的例子，两条水平行都是乘二的短正合列，三条竖直箭头 $u,v,w$ 也是乘二。保留水平与竖直的区别便能逐项计算。$K_u=K_v=0$，$K_w=\mathbb Z/2$，$Q_u=Q_v=Q_w=\mathbb Z/2$。$i_Q$ 在代表元上乘二，因而是零映射，$p_Q$ 是模二约化诱导的恒等映射。

对 $x=[1]\in K_w$，在上行中取 $b_0=1$，得到 $v(b_0)=2=i'(1)$，故 $\delta([1])=[1]$。取 $b_0=3$ 也得到同一个余核类，因为 $v(3)=6=i'(3)$，而 $3-1=2=u(1)$。删去起首的零项后，正合列成为

$$
0\longrightarrow\mathbb Z/2\xrightarrow{1}\mathbb Z/2
\xrightarrow{0}\mathbb Z/2\xrightarrow{1}\mathbb Z/2\longrightarrow0.
$$

连接态射在这里来自两行中一次提升和一次沿核的回取。复形把一串相邻箭头排成不同次数，在每个次数都可以同样比较核与像。

## 练习

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ha-exact-1">

**练习 1.1**　在 $\mathbb Z/3\to\mathbb Z/6\to\mathbb Z/2$ 中，第一箭头将 $[x]$ 送到 $[2x]$，第二箭头将模六类约化为模二类。验证两端添零后得到短正合列，并求第二箭头的一个同态右逆。

</div>

<div data-mb-exercise="ha-exact-2">

**练习 1.2**　在定理 1.8 的交换图中，分别证明以下结论。若 $u,w$ 均为单态射，则 $v$ 为单态射。若 $u,w$ 均为满态射，则 $v$ 为满态射。

</div>

<div data-mb-exercise="ha-exact-3">

**练习 1.3**　蛇引理交换图的两行均为 $0\to\mathbb Z\xrightarrow{\times6}\mathbb Z\to\mathbb Z/6\to0$，竖直箭头均为乘四。求 $K_w$、$Q_u$、$Q_v$、$Q_w$，并计算 $\delta$、$i_Q$、$p_Q$。

</div>

<div data-mb-exercise="ha-exact-4">

**练习 1.4**　令 $p:\mathbb Z\to\mathbb Z/2$ 为约化映射，$x=1_{\mathbb Z/2}$。说明为什么 $x$ 在模范畴中没有沿 $p$ 的提升。给出一个满态射 $e$，使 $xe$ 有提升。

</div>
