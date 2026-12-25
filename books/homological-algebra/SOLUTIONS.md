# 习题解答

## 第一章

<div data-mb-solution="ha-exact-1-solution" data-mb-for="ha-exact-1">

**解答 1.1**　模三代表元相差 $3t$ 时，乘二后相差 $6t$，所以第一箭头良定义。它的核为零，因为 $6\mid 2x$ 蕴含 $3\mid x$。第二箭头良定义且满射。它的核是模六偶数类 $\{[0],[2],[4]\}$，恰是第一箭头的像。

令 $s:\mathbb Z/2\to\mathbb Z/6$ 送 $[y]$ 到 $[3y]$。代表元相差 $2t$ 时像相差 $6t$，所以 $s$ 良定义且是同态。由于 $3y\equiv y\pmod 2$，约化后复合为恒等，$s$ 为右逆。

</div>

<div data-mb-solution="ha-exact-2-solution" data-mb-for="ha-exact-2">

**解答 1.2**　设 $u,w$ 为单态射。若 $b:T\to B$ 满足 $vb=0$，则 $wpb=p'vb=0$。消去 $w$ 得 $pb=0$，故 $b=ia_0$。由 $i' u a_0=vb=0$ 以及 $i',u$ 为单态射得 $a_0=0$，从而 $b=0$。用第 1 章命题 1.4 得 $v$ 为单态射。

设 $u,w$ 为满态射。给定 $b':T\to B'$，先沿 $w$ 提升 $p'b'$，再沿 $p$ 提升所得 $c:T'\to C$ 得到 $b$。如此换基后 $wpb=p'b'$。于是 $b'-vb=i'a'_0$，由 $u$ 为满态射，再换基一次可写 $a'_0=u a_0$。这给出 $b'=v(b+ia_0)$。由第 1 章引理 1.7，特别将检验用在 $b'=1_{B'}$ 上，可知 $\operatorname{im}v\to B'$ 有右逆，故是同构，$v$ 为满态射。

</div>

<div data-mb-solution="ha-exact-3-solution" data-mb-for="ha-exact-3">

**解答 1.3**　若 $[x]_6\in K_w$，则 $6\mid4x$，等价于 $3\mid x$，故 $K_w=\{[0]_6,[3]_6\}$。在两个整数项上取乘四的余核得到 $Q_u=Q_v=\mathbb Z/4$。在 $\mathbb Z/6$ 中，乘四的像是 $\{[0]_6,[2]_6,[4]_6\}$，所以 $Q_w$ 由模二约化识别为 $\mathbb Z/2$。

取 $[3]_6$ 的整数提升 $3$，向下乘四得 $12$，而 $12=6\cdot 2$，所以

$$
\delta([3]_6)=[2]_4.
$$

$i_Q$ 在模四类上乘六，即乘二。$p_Q$ 从模四类诱导为模二约化。$\delta$ 的像是模四乘二的核 $\{[0]_4,[2]_4\}$，而 $i_Q$ 的像是模二约化的核。这里可以直接核对连接态射两侧的正合性。

</div>

<div data-mb-solution="ha-exact-4-solution" data-mb-for="ha-exact-4">

**解答 1.4**　若 $y:\mathbb Z/2\to\mathbb Z$ 满足 $p y=x$，则 $2y([1])=y(2[1])=0$，从而 $y([1])=0$，与 $p y([1])=[1]$ 矛盾。取 $e=p:\mathbb Z\to\mathbb Z/2$，则 $xe=p$，它沿 $p$ 的提升可取 $1_{\mathbb Z}$。

</div>

## 第二章

<div data-mb-solution="ha-complex-1-solution" data-mb-for="ha-complex-1">

**解答 2.1**　$q_3(6x)=0$ 对每个整数 $x$ 成立。其余相邻微分的复合至少有一个因子为零，故这是复形。次数 $2$ 的微分单射，故 $H_2=0$。次数 $1$ 的循环是 $3\mathbb Z$，边界是 $6\mathbb Z$，所以

$$
H_1=3\mathbb Z/6\mathbb Z\cong\mathbb Z/2.
$$

最后的同构把 $[3t]$ 送到 $[t]_2$。$q_3$ 满射，次数 $0$ 的每个循环都是边界，故 $H_0=0$。其他各次对象为零，故其同调为零。

</div>

<div data-mb-solution="ha-complex-2-solution" data-mb-for="ha-complex-2">

**解答 2.2**　链同伦的唯一可能非零分量是 $h_0:\mathbb Z\to\mathbb Z$，它必为乘某个整数 $k$ 的映射。次数 $0$ 的等式要求 $a-b=mk$。反过来，若有这样的 $k$，取 $h_0=\times k$。次数 $0$ 的 $d_1h_0$ 与次数 $1$ 的 $h_0d_1$ 均为乘 $mk$，其他次数等式两边都为零。由此得到所需链同伦。

</div>

<div data-mb-solution="ha-complex-3-solution" data-mb-for="ha-complex-3">

**解答 2.3**　$9\cdot2=3\cdot6$，所以微分方块交换，其余方块有零项。诱导态射为

$$
\mathbb Z/6\longrightarrow\mathbb Z/9,\qquad [x]_6\longmapsto[3x]_9.
$$

它在 $[x]_6$ 上取零当且仅当 $3\mid x$，故核是 $\{[0]_6,[3]_6\}\cong\mathbb Z/2$。像是 $\{[0]_9,[3]_9,[6]_9\}\cong\mathbb Z/3$。模九类约化为模三类的满射恰以这个像为核，故余核为 $\mathbb Z/3$。

</div>

<div data-mb-solution="ha-complex-4-solution" data-mb-for="ha-complex-4">

**解答 2.4**　选取 $Z_n(C)=B_n(C)\oplus L_n$ 与 $C_n=Z_n(C)\oplus U_n$。对象 $L_n$ 经商投影与 $H_n(C)$ 同构，令 $L$ 为这些 $L_n$ 组成的零微分复形。包含 $i:L\to C$ 为链映射，因为 $L_n$ 由循环组成。投影 $p:C\to L$ 为链映射，因为每次微分的像都在 $B_{n-1}(C)$，被 $p_{n-1}$ 消去。逐次有 $pi=1_L$。

微分限制为同构 $d_n|_{U_n}:U_n\to B_{n-1}(C)$，因为其核与 $U_n$ 的交为零，且任一边界都可由其原像的 $U_n$ 分量取得。定义 $h_n$ 在 $B_n(C)$ 上为 $(d_{n+1}|_{U_{n+1}})^{-1}$，在 $L_n$ 与 $U_n$ 上为零。

在 $B_n(C)$ 上，$d_{n+1}h_n$ 为恒等，$h_{n-1}d_n$ 为零。在 $U_n$ 上，$d_{n+1}h_n$ 为零，$h_{n-1}d_n$ 为恒等。在 $L_n$ 上，两项都为零。这逐项给出

$$
1_C-ip=dh+hd.
$$

所以 $p$ 与 $i$ 互为同伦逆。再用逐次同构 $L_n\to H_n(C)$，得到 $C$ 到由 $H_n(C)$ 组成的零微分复形的所求同伦等价。所选择的补空间给出了具体的链映射与链同伦。

</div>

## 第三章

<div data-mb-solution="ha-cone-1-solution" data-mb-for="ha-cone-1">

**解答 3.1**　锥在次数 $1$ 为源的 $\mathbb Z$，在次数 $0$ 为目标的 $\mathbb Z$，微分乘六。第三章命题 3.3 把锥长正合列对应的片段化为 $0\to H_1(\operatorname{Cone})\to\mathbb Z\xrightarrow{\times6}\mathbb Z\to H_0(\operatorname{Cone})\to0$。乘六单射且余核为 $\mathbb Z/6$，所以只剩 $H_0\cong\mathbb Z/6$。

</div>

<div data-mb-solution="ha-cone-2-solution" data-mb-for="ha-cone-2">

**解答 3.2**　写 $\Phi(x,y)=(x+h y,y)$，其中 $y$ 在次数 $n-1$。先用 $\Phi$ 再施加目标微分，首项为 $dx+dh y+g y$。另一顺序的首项是 $dx+f y-hd y$，由同伦等式两者相等。第二项均为 $-d y$。用 $(x,y)\mapsto(x-hy,y)$ 给出逆，故 $\Phi$ 为链同构。

</div>

<div data-mb-solution="ha-cone-3-solution" data-mb-for="ha-cone-3">

**解答 3.3**　次数零取模二约化，次数一取零。这与微分交换，且在零次同调诱导恒等，其余次数两边同调为零。锥在次数 $2,1,0$ 依次为 $\mathbb Z,\mathbb Z,\mathbb Z/2$，箭头依次乘 $-2$ 与模二约化。其余项均为零，三项列正合，所以无环。

</div>

## 第四章

<div data-mb-solution="ha-resolution-1-solution" data-mb-for="ha-resolution-1">

**解答 4.1**　若 $\mathbb Z/m$ 投射，则模 $m$ 的约化 $\mathbb Z\to\mathbb Z/m$ 可提升恒等而得到截面。任何 $\mathbb Z/m\to\mathbb Z$ 均为零，因为像被 $m$ 消去，故截面不存在。若 $P\to A$ 有截面且 $P$ 投射，给定 $A\to Y$ 与满射 $X\to Y$，先与 $P\to A$ 复合再提升，最后与截面 $A\to P$ 复合，便得到所求提升。

</div>

<div data-mb-solution="ha-resolution-2-solution" data-mb-for="ha-resolution-2">

**解答 4.2**　次数零乘三，次数一乘二，因为 $9\cdot2=3\cdot6$。任一提升的次数零乘数必须形如 $3+9k$。链条件再迫使次数一的乘数为 $2+6k$。取同伦 $h_0$ 为乘 $k$ 即说明两个提升的差在零次是 $9h_0$，在一次是 $h_0\cdot 6$。

</div>

<div data-mb-solution="ha-resolution-3-solution" data-mb-for="ha-resolution-3">

**解答 4.3**　前一个箭头为自然包含，后一个为商映射，所以列正合。$\mathbb Q$ 和 $\mathbb Q/\mathbb Z$ 都可除，由命题 4.2 中的论证为内射。取 Hom 后得到 $0\to(\mathbb Q/\mathbb Z)[m]$，两项分别在次数 $0,1$。因为有理数群无非零 $m$-挠元，第一项为零。

</div>

## 第五章

<div data-mb-solution="ha-derived-functor-1-solution" data-mb-for="ha-derived-functor-1">

**解答 5.1**　任取短正合列，长正合列中在 $F(A')$ 前一项为 $L_1F(A'')=0$，故 $F(A')\to F(A)$ 单射。右正合性已给出剩下的正合关系，所以 $F$ 正合。

</div>

<div data-mb-solution="ha-derived-functor-2-solution" data-mb-for="ha-derived-functor-2">

**解答 5.2**　第一列给出 $R^2G(X)\cong R^1G(Q)$、$R^3G(X)\cong R^2G(Q)$。第二列中 $R^{>0}G(J)$ 为零，故 $R^1G(Q)\cong\operatorname{coker}(G(J)\to G(W))$，而 $R^2G(Q)\cong R^1G(W)$。

</div>

<div data-mb-solution="ha-derived-functor-3-solution" data-mb-for="ha-derived-functor-3">

**解答 5.3**　用 $[1]_n\mapsto[1/n]$ 把 $\mathbb Z/n$ 送进 $\mathbb Q/\mathbb Z$。其像为乘 $n$ 的核，乘 $n$ 满射，因为任意有理数代表可先除以 $n$。因此内射分解的两个内射项都是 $\mathbb Q/\mathbb Z$，微分乘 $n$。取 $G$ 后，两项均为 $(\mathbb Q/\mathbb Z)[m]\cong\mathbb Z/m$，微分仍乘 $n$。故一次上同调为 $\mathbb Z/\gcd(m,n)$。

</div>

## 第六章

<div data-mb-solution="ha-ext-1-solution" data-mb-for="ha-ext-1">

**解答 6.1**　Hom 是模九类中被六消去的元素，由 $[3]_9$ 生成，故同构于 $\mathbb Z/3$。Ext 是 $\mathbb Z/9$ 关于乘六的像的余核，同样同构于 $\mathbb Z/3$。取首项生成元 $e$ 满足 $9e=0$，取末项生成元的提升 $p$，关系模生成元为 $6$。它映到 $e$，故推出给出关系 $6p=e$。中项由 $e,p$ 及关系 $9e=0$、$6p=e$ 呈示，等价地由阶五十四的 $p$ 生成。

</div>

<div data-mb-solution="ha-ext-2-solution" data-mb-for="ha-ext-2">

**解答 6.2**　用 $\mathbb Z\xrightarrow{\times m}\mathbb Z$ 分解 $\mathbb Z/m$，将恒等映射视为次数零的循环。它的代表 $\mathbb Z\to\mathbb Z/m$ 沿右端约化可提升为整数上的恒等。取上链微分得到乘 $m$。沿首箭头乘 $m$ 回到首项，得到乘一。因此连接态射将恒等送到 $[1]_m$。

</div>

<div data-mb-solution="ha-ext-3-solution" data-mb-for="ha-ext-3">

**解答 6.3**　对 $k$ 的周期自由分解取 $\operatorname{Hom}_R(-,R)$ 得到各项为 $R$、每条微分乘 $\epsilon$ 的上链复形。正次数的核与像同为 $\epsilon R$，故该处上同调为零。在次数零只有核 $\epsilon R$，这就是 $\operatorname{Hom}_R(k,R)$，其 $k$-维数为一。

</div>

<div data-mb-solution="ha-ext-dimension-integers-solution" data-mb-for="ha-ext-dimension-integers">

**解答 6.4**　记 $A=\mathbb Z/m$。乘 $m$ 的映射 $\mathbb Z\to\mathbb Z$ 单射且余核为 $A$，给出一阶自由分解。令 $D=\mathbb Q/\mathbb Z$。$D$ 可除，因而由命题 4.2 的证明可知它是内射阿贝尔群。乘 $m$ 的映射 $D\to D$ 满射，核由 $[1/m]$ 生成且阶为 $m$，故 $0\to A\xrightarrow{[1]_m\mapsto[1/m]}D\xrightarrow{\times m}D\to0$ 是一阶内射分解。

对第一条分解取 $\operatorname{Hom}_{\mathbb Z}(-,A)$，上链微分为乘 $m$，即零，于是 $\operatorname{Ext}^1_{\mathbb Z}(A,A)\cong A\ne0$。在命题 6.4 中以 $d=0$ 分别检验两个变量，否定长度为零的投射与内射分解。因此 $\operatorname{pd}_{\mathbb Z} A=\operatorname{id}_{\mathbb Z} A=1$。

</div>

<div data-mb-solution="ha-ext-dimension-short-exact-solution" data-mb-for="ha-ext-dimension-short-exact">

**解答 6.5**　对任意左模 $B$，第一变量的长正合列在次数 $d+1$ 给出

$$
\operatorname{Ext}^{d+1}_R(N,B)\longrightarrow
\operatorname{Ext}^{d+1}_R(M,B)\longrightarrow
\operatorname{Ext}^{d+1}_R(L,B).
$$

由命题 6.4，首尾两群都为零，故中间群为零。对所有 $B$ 都如此，再用该命题得到 $\operatorname{pd}_R M\le d$。取 $R=\mathbb Z$，在 $0\to\mathbb Z\xrightarrow{\times2}\mathbb Z\to\mathbb Z/2\to0$ 中，前两模是自由的，末模由上一题有投射维数 $1$。

</div>

## 第七章

<div data-mb-solution="ha-tor-1-solution" data-mb-for="ha-tor-1">

**解答 7.1**　分解 $\mathbb Z/4$ 得到模六的乘四映射，其核是 $\{[0]_6,[3]_6\}$。分解 $\mathbb Z/6$ 得到模四的乘六映射，其核是 $\{[0]_4,[2]_4\}$。两份分解在次数二均为零，所以边界均为零，两次计算均得到 $\mathbb Z/2$。

</div>

<div data-mb-solution="ha-tor-2-solution" data-mb-for="ha-tor-2">

**解答 7.2**　中间的 $R$ 自由，故连接箭头从 $\operatorname{Tor}_1$ 单射到 $R\otimes_R N\cong N$，像是 $N\xrightarrow{\times t^a}N$ 的核，即 $(t^{\max(0,b-a)})/(t^b)$。取 $a=b$，这个像为整个非零模 $N$，故 $N$ 不平坦。

</div>

<div data-mb-solution="ha-tor-3-solution" data-mb-for="ha-tor-3">

**解答 7.3**　与两项分解张量后，一次同调为 $\ker(\times m:M\to M)$，它因 $M$ 无挠而为零。反之若取 $M=\mathbb Z/m$，乘 $m$ 为零，一次同调即为整个 $\mathbb Z/m$。据第七章的一次 Tor 判据，$m\ge2$ 时 $\mathbb Z/m$ 不是平坦模。

</div>

<div data-mb-solution="ha-universal-coefficients-two-relations-answer" data-mb-for="ha-universal-coefficients-two-relations">

**解答 7.4**　整数同调为 $H_0(C)=\mathbb Z/6$、$H_1(C)=\mathbb Z/2$、$H_2(C)=0$。模 $4$ 后两个非零整数系数都成为乘 $2$，所以张量同调从零次起分别是 $N/2N$、$N[2]a\oplus (N/2N)b$、$N[2]c$。其中一次的 $a$ 分量记录乘 $6$ 后新出现的核，对应 $\operatorname{Tor}_1^{\mathbb Z}(H_0(C),N)$。Hom 的零次微分将 $u$ 送到 $(2u,0)$，一次将 $(v,w)$ 送到 $2w$。故上同调从零次起分别是 $N[2]$、$(N/2N)\oplus N[2]$、$N/2N$，一次的第一个分量对应 $\operatorname{Ext}^1_{\mathbb Z}(H_0(C),N)$。这里 $N[2]$ 与 $N/2N$ 都同构于 $\mathbb Z/2$。

</div>

<div data-mb-solution="ha-tor-dimension-divisible-torsion-solution" data-mb-for="ha-tor-dimension-divisible-torsion">

**解答 7.5**　令 $D=\mathbb Q/\mathbb Z$。正合增广列 $\mathbb Z\to\mathbb Q\to D$ 中，$\mathbb Z$ 自由、$\mathbb Q$ 平坦，所以 $\operatorname{fd}_{\mathbb Z}D\le1$。用 $\mathbb Z/m$ 的乘 $m$ 自由分解计算 Tor，张量后在次数 $1,0$ 得到 $D\xrightarrow{\times m}D$。乘 $m$ 满射，因为可以把任意有理数代表除以 $m$。一次同调是核，由 $[1/m]$ 生成且阶为 $m$。零次为余核，等于零；次数 $j\ge2$ 时链群为零。一次 Tor 非零，由命题 7.5 判定 $\operatorname{fd}_{\mathbb Z}D=1$。

</div>

<div data-mb-solution="ha-tor-dimension-dual-numbers-solution" data-mb-for="ha-tor-dimension-dual-numbers">

**解答 7.6**　将 $k$ 认作 $R/(\epsilon)$。由 $\ker(\times\epsilon)=\epsilon R=\operatorname{im}(\times\epsilon)$，以各非负次的一个 $R$、各正次微分乘 $\epsilon$ 及零次商映射给出 $k$ 的自由分解。张量另一个 $k$ 后，每次得到 $k$，每条微分为零。因此 $\operatorname{Tor}^R_j(k,k)\cong k$ 对所有 $j\ge0$ 成立。对任何有限 $d$，命题 7.5 所需的 $\operatorname{Tor}^R_{d+1}(-,k)$ 全消失条件都被右模 $k$ 违反，故 $\operatorname{fd}_R k=\infty$。

</div>

## 第八章

<div data-mb-solution="ha-spectral-1-solution" data-mb-for="ha-spectral-1">

**解答 8.1**　第一列的纵复形仍是恒等箭头，故 $E_1=E_2$ 只在 $(2,0)$ 与 $(0,1)$ 各有一份 $\mathbb Z$。这时 $d(x+b)=0$，所以二次微分为零。此后没有其他可能连接两项的微分，$E_2$ 已稳定。直接算总微分，有 $d(x)=a$、$d(b)=-a$，因此核由 $x+b$ 生成，余核由 $z$ 生成。总同调在次数 $2,1$ 各为 $\mathbb Z$。

</div>

<div data-mb-solution="ha-spectral-2-solution" data-mb-for="ha-spectral-2">

**解答 8.2**　$E_0$ 在 $(1,0)$、$(0,0)$ 各有一份 $\mathbb Z$，微分在关联分次中为零，因此 $E_1=E_0$。原微分恰降低一层，所以 $d_1$ 从 $(1,0)$ 到 $(0,0)$ 乘 $m$。取同调后只在 $(0,0)$ 余下 $\mathbb Z/m$，故 $E_2$ 为稳定页。

</div>

<div data-mb-solution="ha-spectral-3-solution" data-mb-for="ha-spectral-3">

**解答 8.3**　$\mathbb Z/4$ 的第一层取偶数类子群，第二层取全群。$\mathbb Z/2\oplus\mathbb Z/2$ 的第一层取第一因子，第二层也取全群。两者的两个滤过商都为 $\mathbb Z/2$，且因为原复形只有零次，各页上无非零微分。总同调分别就是两个原群。前者有阶四元素，后者每个非零元素均为二阶，故关联分次没有决定总同调的群结构。

</div>

## 第九章

<div data-mb-solution="ha-derived-category-1-solution" data-mb-for="ha-derived-category-1">

**解答 9.1**　将次数 $-1,0$ 上乘 $m$ 的自由两项复形送到集中在次数 $-1$ 的 $\mathbb Z/n$。链映射只需指定源次数 $-1$ 的 $1$ 的像 $[a]_n$。若同伦的唯一可能非零分量在源次数零取值 $[b]_n$，则它改变原映射的 $-1$ 次分量为 $[mb]_n$。因而所求群为 $(\mathbb Z/n)/m(\mathbb Z/n)\cong\mathbb Z/\gcd(m,n)$。

</div>

<div data-mb-solution="ha-derived-category-2-solution" data-mb-for="ha-derived-category-2">

**解答 9.2**　$\ker q\to B$ 单射，故此两项复形在次数 $-1$ 无上同调。零次上同调是 $B/\ker q$，经 $q$ 与 $C$ 同构。投影到 $C[0]$ 的链映射因而是拟同构。若两项都投射，用这个复形代表 $C$ 后，由第九章命题 9.3，出发的导出态射可用到目标复形的链映射模链同伦计算。

</div>

<div data-mb-solution="ha-derived-category-3-solution" data-mb-for="ha-derived-category-3">

**解答 9.3**　将引理 9.2 应用于该复形的恒等映射，源有界上方且逐次投射，目标无环，故恒等零同伦。第二章例子的 $\mathbb Z/m$ 是次数零的模，若它投射则 $\mathbb Z\to\mathbb Z/m$ 会分裂，已经由第四章习题证明不可分裂。其余两个整数项自由。

</div>

## 第十章

<div data-mb-solution="ha-triangle-1-solution" data-mb-for="ha-triangle-1">

**解答 10.1**　锥为 $Y\oplus X[1]$，微分不再含有跨分量项。第二箭头是 $Y$ 的包含，第三箭头是 $X[1]$ 的负投影。旋转后依次是

$$
Y\longrightarrow Y\oplus X[1]\xrightarrow{-\pi}X[1]
\xrightarrow{0}Y[1].
$$

</div>

<div data-mb-solution="ha-triangle-2-solution" data-mb-for="ha-triangle-2">

**解答 10.2**　$\tau_{\le-1}X$ 仅在 $-1$ 次有乘二的核，即模四偶数类群，故 $H^{-1}\cong\mathbb Z/2$。$\tau_{\ge0}X$ 仅在零次有乘二的余核，也同构于 $\mathbb Z/2$，故 $H^0\cong\mathbb Z/2$。截断三角的左项给出负一次上同调，右项给出零次上同调，中项保留了原微分。

</div>

<div data-mb-solution="ha-triangle-3-solution" data-mb-for="ha-triangle-3">

**解答 10.3**　$M[0]$ 集中在次数零，属于 $D^{\le0}$，而 $N[-1]$ 集中在次数一，属于 $D^{\ge1}$。正交关系给出零态射群。也可把 $M$ 换成次数均 $\le0$ 的逐次投射分解，其到集中在次数一的复形的逐次链映射只能为零。

</div>

## 第十一章

<div data-mb-solution="ha-derived-tensor-1-solution" data-mb-for="ha-derived-tensor-1">

**解答 11.1**　对 $R/(t^m)$ 取上次数 $-1,0$ 的两项自由分解，微分乘 $t^m$。取 $S\otimes_R-$ 后微分为零，因为 $t$ 在 $S$ 中为零。故 $H^{-1}\cong S$、$H^0\cong S$，其余次数为零。普通换底得到 $S\otimes_R R/(t^m)\cong S$，即零次部分。

</div>

<div data-mb-solution="ha-derived-tensor-2-solution" data-mb-for="ha-derived-tensor-2">

**解答 11.2**　$\underline{\operatorname{Hom}}_R(P,M[0])^n=\operatorname{Hom}_R(P^{-n},M)$。若 $P$ 的次数在 $[a,b]$，则该模型在 $[-b,-a]$ 以外为零。令 $M=R$ 后，每项是 $P^{-n}$ 的 $R$-线性对偶。有限生成投射模是有限自由模的直和项，取对偶保留这一分解，所以对偶仍为有限生成投射。

</div>

<div data-mb-solution="ha-derived-tensor-3-solution" data-mb-for="ha-derived-tensor-3">

**解答 11.3**　左侧用 $S\otimes^{\mathbf L}S\cong S[1]\oplus S$ 计算，第一因子给出 $\operatorname{Ext}^1_{\mathbb Z}(S,\mathbb Z)\cong S$，第二因子给出 $\operatorname{Ext}^2_{\mathbb Z}(S,\mathbb Z)=0$。右侧由 $\mathbf R\underline{\operatorname{Hom}}(S,\mathbb Z)\cong S[-1]$ 得到 $\operatorname{Hom}_D(S,S[1])=\operatorname{Ext}^1_{\mathbb Z}(S,S)\cong S$，两个结果一致。

</div>

## 第十二章

<div data-mb-solution="ha-worked-1-solution" data-mb-for="ha-worked-1">

**解答 12.1**　模 $2$ 后 $g$ 作用平凡，两个交替的微分都为零。在次数 $2j$，把模 $2$ 上链 $1$ 提升为符号系数中的整数 $1$。它的上边界为 $-2$，沿首箭头乘 $2$ 提回得到 $-1$。奇数次上同调中这代表非零的模二类，故每个所求连接同态均为同构。

</div>

<div data-mb-solution="ha-worked-2-solution" data-mb-for="ha-worked-2">

**解答 12.2**　写 $S=R/(x)\cong k[y]$。分解与它张量后成为 $S\xrightarrow{\binom{-y}{0}}S^2\xrightarrow{(0\ \ y)}S$，放在次数 $2,1,0$。因乘 $y$ 在 $S$ 上单射，二次同调为零。一次循环为 $S\oplus0$，边界为 $yS\oplus0$，故一次同调为 $k$。零次余核也是 $S/yS\cong k$，更高次数为零。

</div>

<div data-mb-solution="ha-worked-3-solution" data-mb-for="ha-worked-3">

**解答 12.3**　逐次除去前面的变量后，商环仍为剩余变量的多项式环，下一变量乘法单射。这些变量生成的理想为真理想，所以是正则序列。张量到 $k$ 后，微分的所有系数均为零，次数 $0,1,2,3$ 的项分别为 $k,k^3,k^3,k$，基由对应的外积给出。同调等于这些项。

</div>

<div data-mb-solution="ha-c2-mod-two-cup-answer" data-mb-for="ha-c2-mod-two-cup">

**解答 12.4**　在 $\mathbb F_2$ 中 $g-1$ 与 $1+g$ 都作用为零。每个次数只有一个非零类，由在 $e_n$ 上取值 $1$ 的上链表示。若 $a$ 为一次的这个类，对角公式给出 $a^p\smile a^q=a^{p+q}$，因为 $g^p$ 仍作用为恒等。因此分次环为 $\mathbb F_2[a]$，$a$ 在次数一。模二约化将两种整数系数都送到平凡模 $\mathbb F_2$，故 $u\mapsto a$、$\eta\mapsto a^2$。

</div>

## 第十三章

<div data-mb-solution="ha-unbounded-1-solution" data-mb-for="ha-unbounded-1">

**解答 13.1**　逐项相容的模 $2^{n+1}$ 类给出 $\mathbb Z_2$ 的定义，即逆极限为 $\mathbb Z_2$。每个转移均满射，故 $R^1\varprojlim=0$。整数乘二塔的逆极限为零，而第一次导出逆极限是 $\mathbb Z_2/\mathbb Z$。前一塔逐次记录同一个二进整数的有限约化，后一塔要求整数代表能一直被二整除。

</div>

<div data-mb-solution="ha-unbounded-2-solution" data-mb-for="ha-unbounded-2">

**解答 13.2**　因为所有转移为零，$\Delta$ 是积上的恒等。核与余核都为零，故所有 $R^i\varprojlim$ 都为零。对每个固定 $n$，$A_n$ 的恒等像是 $B$，来自任何更高项的像都为零，从第一步开始即稳定，满足 Mittag–Leffler 条件。

</div>

<div data-mb-solution="ha-unbounded-3-solution" data-mb-for="ha-unbounded-3">

**解答 13.3**　每层只有零次的上同调 $\mathbb Z$。在次数零，Milnor 短正合列的左端为零，右端是整数乘二塔的逆极限，也为零。在次数一，右端为零，而左端是该塔的 $R^1\varprojlim=\mathbb Z_2/\mathbb Z$。其余次数两端均为零。因此导出逆极限唯一可能非零的上同调位于次数一，且等于这个商。

</div>

<div data-mb-solution="ha-semifree-unbounded-hom-solution" data-mb-for="ha-semifree-unbounded-hom">

**解答 13.4**　对每个 $j\in\mathbb Z$，将两项分解 $Q_j$ 放在 $j-1,j$ 次，在 $j$ 次取商映射到 $X^j$。令 $P=\bigoplus_j Q_j$。先加入各份 $Q_j$ 的 $j$ 次生成元，再加入各份的 $j-1$ 次生成元，得到半自由过滤。每份 $Q_j$ 仅在 $j$ 次有上同调 $\mathbb Z/\ell$，故直和到 $X$ 的映射为拟同构。内部 Hom 的第 $n$ 次在 $P^{-n}$ 上取值。这个模由 $Q_{-n}$ 的末项与 $Q_{1-n}$ 的首项各贡献一份 $\mathbb Z$，所以 Hom 的各次项为 $(\mathbb Z/\ell)^2$。其微分由乘 $\ell$ 的箭头诱导，在目标中为零。因此每次上同调均为 $(\mathbb Z/\ell)^2$。

</div>

## 第十四章

<div data-mb-solution="ha-telescope-pruefer-solution" data-mb-for="ha-telescope-pruefer">

**解答 14.1**　将第 $n$ 层的 $[a]\in\mathbb Z/2^{n+1}$ 送到 $a/2^{n+1}+\mathbb Z$。改变代表元只增加一个整数，所以上式良定义。下一层把 $a$ 送到 $2a$，而 $2a/2^{n+2}=a/2^{n+1}$，故各层公式相容。每个 $\mathbb Z[1/2]/\mathbb Z$ 中的元素可取这种形式，所以直极限到商群的映射满。若一个代表的像为零，则 $a/2^{n+1}$ 是整数，故 $a$ 已在该层模 $2^{n+1}$ 时为零，映射单射。由定理 14.4，望远镜的上同调是逐次直极限的上同调。后者只在零次有一项，就是所求的商群。

</div>

<div data-mb-solution="ha-telescope-nilpotent-shift-solution" data-mb-for="ha-telescope-nilpotent-shift">

**解答 14.2**　对每个 $n$，$\sigma^m\iota_n$ 等于 $\iota_{n+m}$ 复合那 $m$ 张箭头的乘积，所以为零。因各 $\iota_n$ 的像生成直和，$\sigma^m=0$。有限和 $\sum_{j=0}^{m-1}\sigma^j$ 是链映射，左右与 $1-\sigma$ 相乘都等于 $1-\sigma^m=1$。因此 $\operatorname{Cone}(1-\sigma)$ 与 $\operatorname{Cone}(1)$ 同构（在锥的第二分量用 $1-\sigma$ 识别），后者由定理 14.4 证明中的 $h(y,x)=(0,y)$ 收缩。

若只知道各箭头在上同调上为零，仍有 $\varinjlim H^j(X_n)=0$，因为每个元素走一步就成为零。由定理 14.4，望远镜无环；此时不能从给定假设推出 $\sigma$ 在复形层面幂零，所以前一段给出的链层可逆性与收缩公式不适用。

</div>

<div data-mb-solution="ha-telescope-localization-ext-solution" data-mb-for="ha-telescope-localization-ext">

**解答 14.3**　由例 14.5，望远镜在导出范畴中同构于 $\mathbb Z[1/2][0]$。对 $Y=\mathbb Z[0]$，$\operatorname{Hom}_{D(\mathbb Z)}(X_n,Y)=\mathbb Z$，前合成转移乘二仍为乘二，故右端是第 13.3 节的零逆极限。左端塔的每一项 $\operatorname{Hom}_{D(\mathbb Z)}(\mathbb Z[1],\mathbb Z[0])$ 为零，因为将源移位移到目标后，它是 $\mathbb Z[0]$ 到 $\mathbb Z[-1]$ 的 Hom，而后者的零次上同调为零。故第一个 Hom 为零。

对 $Y=\mathbb Z[1]$，右端塔每项是 $\operatorname{Hom}_{D(\mathbb Z)}(\mathbb Z[0],\mathbb Z[1])=0$。左端的塔各项是 $\operatorname{Hom}_{D(\mathbb Z)}(\mathbb Z[1],\mathbb Z[1])=\mathbb Z$，转移仍乘二。第 13.3 节给出它的 $R^1\varprojlim$ 为 $\mathbb Z_2/\mathbb Z$，故第二个 Hom 为 $\mathbb Z_2/\mathbb Z$。由第九章中 Ext 的导出范畴解释，这就是 $\operatorname{Ext}^1_\mathbb Z(\mathbb Z[1/2],\mathbb Z)$。虽然每一层都是自由模，跨层的相容性仍产生了一个扩张群。

</div>

<div data-mb-solution="ha-telescope-infinite-free-not-compact-solution" data-mb-for="ha-telescope-infinite-free-not-compact">

**解答 14.4**　取 $Y_n=R[0]$，则逐次直和就是 $F$，且它代表导出范畴的余积。$F$ 作为零次自由模是有界投射复形；故从 $F$ 到 $F$ 或到 $Y_n$ 的导出态射都是普通模同态（度零链映射，不存在能改变它的同伦）。自然映射左侧的任何元素只在有限多个 $n$ 上有非零分量。因此其像作为 $F\to F$ 的线性映射，像落在相应的有限直和中。$F$ 的恒等映射并非如此，因为对不在那有限集合中的 $n$，第 $n$ 个基向量在该分量上仍为 $1\ne0$。所以自然映射不满，$F$ 不紧。

</div>

<div data-mb-solution="ha-telescope-compact-truncations-solution" data-mb-for="ha-telescope-compact-truncations">

**解答 14.5**　对每个 $j$，当 $a>j$ 时 $X_a^j=X^j$，当 $a>-j$ 时 $Y_a^j=X^j$，从这些编号往后，转移就是恒等。两列转移均可用自然包含作为链映射：上截断的顶端是闭元，下方直接置零的截断在其保留部分保留原微分。由逐项最终稳定，两列逐次直极限均是 $X$；由定理 14.4，两列望远镜在导出范畴中都同构于 $C$。

由紧性和推论 14.9，$\operatorname{id}_C$ 可表示为 $C\to X_a\to C$，其中 $a$ 为某个有限编号。对 $j>a$，$H^j(X_a)=0$，所以 $H^j(C)$ 的恒等映射经过零群，必有 $H^j(C)=0$。同理，将恒等态射表示为 $C\to Y_b\to C$，则 $j<-b$ 时 $H^j(C)=0$。非零上同调只能在有限区间 $[-b,a]$ 中。这给出的是上同调有界性，不单独构造有限生成投射复形的代表。

</div>

## 第十五章

<div data-mb-solution="ha-bar-first-degrees-solution" data-mb-for="ha-bar-first-degrees">

**解答 15.1**　记零次的自由基为 $[]=(1)$。由齐次边界公式，
$$
d_1[g]=(g)-(1)=(g-1)[],\qquad
d_2[g|h]=(g,gh)-(1,gh)+(1,g)=g[h]-[gh]+[g].
$$
因此 $d_1d_2[g|h]=(g(h-1)-(gh-1)+(g-1))[]=0$。在 $S_3$ 的平凡系数 $\mathbb Z/6$ 上，推论 15.3 将 $H^1$ 认成到 $\mathbb Z/6$ 的群同态群。所有对换共轭，去往阿贝尔群时必须有同一个像 $a$，且 $2a=0$。对换生成 $S_3$，所以这个像决定整个同态。反过来，当 $a=0$ 或 $3$ 时，先取符号同态到 $\mathbb Z/2$，再把其非零类送成 $a$，就得到一个同态。故 $H^1(S_3,\mathbb Z/6)\cong\mathbb Z/2$。

</div>

<div data-mb-solution="ha-bar-commuting-generators-solution" data-mb-for="ha-bar-commuting-generators">

**解答 15.2**　记两生成元为 $g,h$。由交叉条件，
$$
f(gh)=a+Tb,\qquad f(hg)=b+Ua.
$$
因两乘积相等，必要条件为 $(T-1)b=(U-1)a$。为证明存在性，令半直积中的乘法为 $(x,s)(y,t)=(x+s y,s+t)$，其中 $s$ 对 $y$ 按给定作用计算。这个乘法结合，因为 $(s+t)\cdot y=s\cdot(t\cdot y)$；单位为 $(0,0)$，$(x,s)$ 的逆为 $(-((-s)\cdot x),-s)$。条件恰好说明 $(a,g)$ 与 $(b,h)$ 可交换。于是由 $(i,j)\mapsto(a,g)^i(b,h)^j$ 得到唯一的群同态，其第二分量是 $\mathbb Z^2$ 上的恒等。写它为 $s\mapsto(f(s),s)$，乘法公式恰变成交叉条件。因此这样的 $f$ 存在且由 $(a,b)$ 唯一决定。零次余边界在两个生成元的值分别为 $(T-1)m,(U-1)m$，所以
$$
H^1(\mathbb Z^2,M)=
\{(a,b)\in M^2:(T-1)b=(U-1)a\}
\Big/\{((T-1)m,(U-1)m):m\in M\}.
$$

</div>

<div data-mb-solution="ha-shapiro-trivial-subgroup-solution" data-mb-for="ha-shapiro-trivial-subgroup">

**解答 15.3**　当 $H=\{1\}$，没有左 $H$ 作用的限制，余诱导模是全体函数 $f:G\to N$，不是只取有限支撑函数。作用仍为 $(g\cdot f)(x)=f(xg)$。若函数不随所有右平移改变，则 $f(g)=f(1)$ 对每个 $g$ 成立，故它是常值函数。反向常值函数固定，所以 $H^0$ 在 $1$ 处取值后等于 $N$。由 Shapiro 引理，正次上同调等于 $H^n(\{1\},N)=\operatorname{Ext}_{\mathbb Z}^n(\mathbb Z,N)$。$\mathbb Z$ 自由，因而 $n>0$ 时这些群均为零。

</div>

<div data-mb-solution="ha-shapiro-permutation-module-solution" data-mb-for="ha-shapiro-permutation-module">

**解答 15.4**　因 $H$ 在 $\mathbb Z$ 上作用平凡，余诱导条件是 $f(hx)=f(x)$，即函数在每个陪集 $Hx$ 上恒定。通过陪集函数来写，右平移作用正是题中的作用，所以 $M=\operatorname{Coind}_H^G\mathbb Z$。由 Shapiro 引理，$H^n(G,M)\cong H^n(H,\mathbb Z)$。$H\cong C_2$，且系数作用平凡。第十二章周期分解给出余边界从次数零起交替为 $0,\times2,0,\times2,\ldots$。所以 $H^0=\mathbb Z$，$H^1=\ker(\times2)=0$，$H^2=\mathbb Z/2$。零次也可直接看：$G$ 在陪集集合上的右作用传递，所以固定函数恰是常值函数。

</div>

<div data-mb-solution="ha-averaging-failure-solution" data-mb-for="ha-averaging-failure">

**解答 15.5**　设 $f:M\to N$ 满且 $n\in N^G$，任选 $m$ 使 $f(m)=n$。令 $m'=|G|^{-1}\sum_{g\in G}gm$。群作用将和中的项重排，所以 $m'$ 固定。由等变性，$f(m')=|G|^{-1}\sum_{g\in G}gn=n$，故固定子模上的箭头满。

再取 $k=\mathbb F_p$、$G=C_p$。增广将每个群元素送到 $1$，是满且等变，右端 $k$ 取平凡作用。左正则作用下的固定元系数必须全相同，因为左乘群元素传递地置换全部基。因此左端固定子模由 $\sum_{g\in G}g$ 张成，这个生成元非零，但在增广下映为 $p=0$。右端固定子模仍是整个 $k$。故固定子模上的箭头是从一维到一维的零映射，不满；缺少 $1/p$ 时，平均不能把一个原像修正成固定原像。

</div>

<div data-mb-solution="ha-bar-normalized-sign-solution" data-mb-for="ha-bar-normalized-sign">

**解答 15.6**　每次的正规化上链群为 $\mathbb Z$，正次通过在 $(t,\ldots,t)$ 取值获得这个坐标。由于 $t^2=1$，余边界公式的中间项都为零。首项乘 $-1$，尾项乘 $(-1)^{n+1}$，故 $n$ 次余边界在 $n$ 为偶数时乘 $-2$，在 $n$ 为奇数时为零。零次公式 $m\mapsto tm-m=-2m$ 也给同样结果。

零次和正偶次的微分都是单射，故同调为零。正奇次的微分为零，前一项的像为 $2\mathbb Z$，故各正奇次同调为 $\mathbb Z/2$。

</div>

<div data-mb-solution="ha-bar-normalized-carry-solution" data-mb-for="ha-bar-normalized-carry">

**解答 15.7**　由平凡作用，$\delta f(g,h)=f(h)-f(gh)+f(g)$，且 $f(1)=0$。四个坐标依次为 $(2a-b,a+b,a+b,2b-a)$。

令 $i\oplus j$ 是 $i+j$ 模三在 $\{0,1,2\}$ 内的代表。先合并 $i,j$ 再加 $\ell$，两次进位之和为
$$
\left\lfloor\frac{i+j}{3}\right\rfloor+
\left\lfloor\frac{(i\oplus j)+\ell}{3}\right\rfloor
=\left\lfloor\frac{i+j+\ell}{3}\right\rfloor.
$$
先合并 $j,\ell$ 得到相同的总进位，所以 $\delta c(t^i,t^j,t^\ell)=0$。当任一参数为 $1$ 时进位为零，故 $c$ 是正规化闭上链。

$c$ 的四个坐标为 $(0,1,1,1)$。若它是 $\delta f$，前两个坐标给出 $2a=b$ 和 $a+b=1$，推出 $3a=1$，在整数中无解。取 $a=1,b=2$，余边界的四个坐标为 $(0,3,3,3)$，即 $3c$。故 $[c]$ 恰有阶三。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 代入式 (16.2)，四项依次为 $ghm_0,-ghm_0,gm_0,-gm_0$，故和为零。取常值一阶上链 $a(g)=m_0$，有 $\delta a(g,h)=gm_0$，所以 $c-\delta a=0$，这就是它的规范化代表。直接用未规范化的 $c$ 时，$(0,1)$ 不是单位，除非 $m_0=0$。实际单位是 $(-m_0,1)$：从左乘时，两项 $-m_0,c(1,g)=m_0$ 抵消；从右乘时，$-g m_0,c(g,1)=gm_0$ 抵消。正是规范化这一步才让单位坐标可以固定为 $(0,1)$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 平凡作用下 $M^{C_4}=M=\mathbb Z/8$，而 $NM=4M=\{0,4\}$，故可取 $a=0,1,2,3$ 为代表。令 $r$ 生成核，$T$ 提升商生成元，关系为 $r^8=1$、$Tr=rT$、$T^4=r^a$。因此中间群是矩阵
$$
\begin{pmatrix}8&-a\\0&4\end{pmatrix}
$$
的整数余核，第一不变因子为各项最大公因数 $d=\gcd(8,4,a)$，两个不变因子的积为行列式绝对值 $32$。所得群对四个 $a$ 依次是 $C_4\times C_8,\ C_{32},\ C_2\times C_{16},\ C_{32}$。特别地，$a=1,3$ 给中间群同构却给不同的扩张类，因为保持核和商的等价只能将 $a$ 改变一个 $4$ 的倍数。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 取负作用的不变元恰为 $0,2$，范数作用 $1+(-1)=0$，故 $H^2(C_2,\mathbb Z/4)\cong\mathbb Z/2$。若 $r$ 生成核、$T$ 提升商生成元，则在两种中间群里都有 $r^4=1$、$TrT^{-1}=r^{-1}$；此外 $a=0$ 时 $T^2=1$，$a=2$ 时 $T^2=r^2$。前者给正方形的旋转和反射所生成的阶八二面体群：取 $r$ 为四分之一转，$T$ 为反射，满足全部关系且生成八个元素。后者取单位四元数 $r=i,T=j$，有 $r^2=T^2=-1$、$jij^{-1}=-i$，得到八元群 $\{\pm1,\pm i,\pm j,\pm k\}$。两种对应都为同构，因为各自的扩张中间群已经有且仅有八个元素。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** $c$ 对两个输入分别可加。平凡作用下，$\delta c(v,w,u)=c(w,u)-c(v+w,u)+c(v,w+u)-c(v,w)$，由两次展开正好相消，且含单位元时 $c$ 为零。取 $v=(1,0),w=(0,1)$，有 $c(v,w)=1$、$c(w,v)=0$。对阿贝尔群的平凡模，$\delta a(v,w)=a(w)-a(v+w)+a(v)$ 关于 $v,w$ 对称，故这个 $c$ 不是余边界。

在式 (16.4) 的群内，令 $U=(0,v)$、$W=(0,w)$。它们不交换，因为 $UW=(1,v+w)$，而 $WU=(0,v+w)$。各自平方为单位，因为 $c(v,v)=c(w,w)=0$；但 $(UW)^2=(1,0)$，由 $c(v+w,v+w)=1$ 得出。这一平方是核的非零元、阶为二，所以 $UW$ 的阶为四。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 令 $u$ 为 $C_q$ 的生成元，把扩张拉回后，中间群由满足 $\pi(e)=f(v)$ 的对 $(v,e)\in C_q\times E$ 组成。若 $T$ 提升 $t$，且 $T^n=i(a)$，则 $(u,T^j)$ 提升 $u$。它的 $q$ 次幂为
$$
(u^q,T^{qj})=\left(1,i\!\left(\frac{qj}{n}a\right)\right).
$$
因此拉回同态是
$$
a+nM\longmapsto \frac{qj}{n}a+qM.
$$
当 $a$ 改为 $a+nb$，新值多出 $qjb\in qM$；当 $j$ 改为 $j+n$，新值多出 $qa\in qM$。所以它确实同时独立于类的代表和同态中指数的代表。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** $t^2$ 在 $M$ 上作用为恒等，因此 $M^K=\mathbb Z^2$，而 $M^G$ 为所有 $(u,u)$。零次限制是自然包含。用 $1,t$ 代表两个陪集，零次转移是在不变元上取范数和 $m+tm$，即
$$
(a,b)\longmapsto(a+b,a+b).
$$
这是 (17.1) 在零次的公式，因为零次闭上链由增广诱导，对每个增广值 $1$ 的基取同一不变元。于是先限制再转移将 $(u,u)$ 送到 $(2u,2u)$，正是 $[G:K]=2$ 倍。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 对 $n\ge1$ 的齐次等变上链 $F$，令
$$
(SF)(g_0,\ldots,g_{n-1})
=|G|^{-1}\sum_{x\in G}F(x,g_0,\ldots,g_{n-1}).
$$
这里 $|G|^{-1}$ 表示乘 $|G|$ 的逆同态。将所有 $g_i$ 替换为 $hg_i$ 再重标 $x=hy$，等变性将因子 $h$ 提到和式外，故 $SF$ 仍等变。计算 $S\delta F$ 时，删去新添的第一参数 $x$ 的项是 $F$；其余项删去某一个旧参数，与 $\delta SF$ 中对应项的符号恰反。故在正次有 $S\delta+\delta S=\operatorname{id}$。特别地，$\delta F=0$ 时 $F=\delta SF$，每个正次闭链都是余边界。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 写 $u=(12),t=(13)$。左陪集 $H$ 在 $H$ 作用下独自成轨道，稳定子为 $H$。其余两个陪集是 $tH,utH$，因为 $t^{-1}ut=(23)\notin H$，二者不同；它们组成第二个轨道，其稳定子是 $H\cap tHt^{-1}=\{1\}$。所以 (17.3) 给恒等项，再加上一项经平凡子群的正次上同调转移的项；后者为零。由此 $\operatorname{res}_H^G\operatorname{cor}_H^G=\operatorname{id}$ 对正次成立。二阶时 $H^2(C_2,\mathbb Z/2)\cong\mathbb Z/2$，其生成元由第十六章的 $T^2$ 非零扩张给出。该元转移后限制回来仍为自己，故转移一定非零。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 若 $T$ 提升 $G$ 的指定生成元，$T^{mn}=i(a)$，则 $T^m$ 提升 $H$ 的指定生成元，且 $(T^m)^n=i(a)$。所以限制 $\mathbb Z/(mn)\to\mathbb Z/n$ 是约化，特别是满射。当限制先应用到 $1\bmod mn$，再作转移，按 (17.2) 得 $m\bmod mn$。因此转移将 $1\bmod n$ 送到 $m\bmod mn$，即 $\bar b\mapsto\overline{mb}$；$b$ 改变一个 $n$ 的倍数时，乘积改变 $mn$ 的倍数，故公式是良定义的。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 推论 17.2 表明整个二阶群被 $12$ 杀死，故每个元素可拆成 $2$-主和 $3$-主两部分（用 $4,3$ 的 Bézout 等式）。$V$ 是 Sylow $2$ 子群，限制在 $2$-主部分上为单射，且像必须在 $A_4$ 共轭下不变。按 (17.4)，$H^2(V,\mathbb Z)$ 是 $\operatorname{Hom}(V,\mathbb Q/\mathbb Z)$。可取一个三循环，它轮换 $V$ 的三个非单位双换位（逐个重标号即可核对）。若一个同态在这种轮换下不变，它在这三个元素上必取同一值 $d$；其中任意两个的乘积是第三个，故 $d+d=d$，于是 $d=0$。因而不变部分为零，没有 $2$-主类。

$C$ 是 Sylow $3$ 子群，限制在 $3$-主部分上单射到 $H^2(C_3,\mathbb Z)\cong\mathbb Z/3$。又 $A_4/V$ 有阶 $3$，商映射限制到 $C$ 为同构，因为 $C\cap V=\{1\}$。因此由商映射拉回的 $H^2(A_4/V,\mathbb Z)$，再限制到 $C$ 时给一个同构，特别是实际得到一个非零的 $3$-主类。所以 $H^2(A_4,\mathbb Z)\cong\mathbb Z/3$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解答。** 从第 $3$ 项到第 $0$ 项写为 $R\xrightarrow{x^2}R\xrightarrow{x^4}R\xrightarrow{x^2}R\to R/(x^2)\to0$，再向左同样交替。与 $k=R/(x)$ 张量后，每个 $x^2,x^4$ 都作用为零，故复形在每个非负次数都是一维且微分为零，$\dim_k\operatorname{Tor}^R_i(R/(x^2),k)=1$ 对所有 $i\ge0$ 成立。在零次这也等于 $(R/(x^2))\otimes_R k\cong k$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** 在 $S=k[x,y]$ 中 $xy$ 非零因子，乘 $x$ 与乘 $y$ 给矩阵分解。降到 $R$ 后，$\cdots\xrightarrow{x}R\xrightarrow{y}R\xrightarrow{x}R\to M\to0$ 为所求。张量 $N\cong k[x]$，正奇数次向右的微分为乘 $x$，单射，所以奇数次 Tor 为零；正偶数次向右的微分为乘 $y=0$，其入边像为 $xN$，故偶数次 Tor 是 $N/xN\cong k$。零次张量同样为 $k$，但理由是取最右微分的余核。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解答。** 此时 $R=k[x,y]/(xy,x^2)$，所有周期映射是乘 $x$。$y$ 非零且 $xy=0$，故 $y$ 在核内；它却不属于 $(x)$，因为再模 $x$ 后在 $k[y]$ 中仍非零。于是核严格包含像。定理的关键是由 $Au=ABv$ 消去 $A$；本例 $A$ 本身乘 $x$，已把非零的 $y$ 杀掉，无法消去。相邻乘积为零只建立复形，并不足以给正合性。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解答。** 直接相乘，两非对角项分别为 $-xz+zx$ 与 $zy-yz$，都为零；两个对角项为 $xy-z^2$，反乘也一样，故 $AB=BA=fI_2$。在 $S$ 中 $f$ 非零因子。$R$ 也是整环：局部化前 $k[x,y,z]/(xy-z^2)$ 的各元素可唯一写成关于 $z$ 次数小于二的式子；送 $x=s^2,y=t^2,z=st$ 后，不同的基单项式 $x^iy^j z^\epsilon$ 映成不同的 $s^{2i+\epsilon}t^{2j+\epsilon}$，故嵌入 $k[s,t]$，局部化后仍为整环。定义 $\psi:R^2\to R$ 为 $\psi(u,v)=-zu+xv$，其像为 $(x,z)$。它是 $\bar B$ 的第二行；若 $\psi(u,v)=0$，由 $xy=z^2$ 得 $x(yu-zv)=z(zu-xv)=0$，因 $x\ne0$ 得第一行也为零。故 $\ker\psi=\ker\bar B=\operatorname{im}\bar A$，余核 $M\cong(x,z)$。它有 (18.2) 的每次秩二分解。剩余域上三个坐标都为零，所以所有微分消失，$\operatorname{Tor}^R_i(M,k)\cong k^2$ 对 $i\ge0$ 成立。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解答。** 把单位条目用换行列移到首位，先缩放成 $1$，再用行列消元把同一行、列的其余条目清零。同步用这些基变换的逆方向改写 $B$，(18.1) 保持成立。写 $B$ 成相同分块，$AB=fI_{P_0}$ 迫使首行是 $(f,0)$，$BA=fI_{P_1}$ 迫使首列是 $(f,0)^{\mathsf T}$，故 $B=f\oplus B'$。模 $f$ 后，这块的 $A$ 是恒等映射，余核为零；$B$ 为零，周期项成对由恒等映射相连，每对都可缩约。因此它不改变余核，并提供一个可删的非最小自由子复形。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 以 $S=k[x]$、$f=x^3$，取源 $(A,B)=(x,x^2)$、目标 $(C,D)=(x^2,x)$。选 $u_0=x,u_1=1$，则 $u_0A=x^2=Cu_1$，$u_1B=x^2=Du_0$，且诱导 $1\mapsto x$。若从 $M=R/(x)$ 先映入自由模，其像各坐标必在 $\operatorname{ann}_R(x)=(x^2)$ 内，再映入 $N=R/(x^2)$ 都变成零。因此非零的 $1\mapsto x$ 不能经自由模分解，也非零同伦。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** $M_3$ 的生成元必须送到 $M_4$ 中被 $x^3$ 杀死的元素，所以像值基为 $x,x^2,x^3$。经自由模的像值恰是 $x^{5-3}M_4=x^2M_4$，由 $x^2,x^3$ 张成。因此稳定 Hom 一维，代表取 $1\mapsto x$。这也与 (19.4) 给出的 $\min(3,4,2,1)=1$ 一致。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 对 $(f,1)$，同一个分解作为源和目标，取 $s_0=0,s_1=1$，(19.2) 的两右端都等于一；余核是自由的 $R$，故恒等映射在稳定 Hom 中为零。对 $(1,f)$ 取 $s_0=1,s_1=0$，同样两式都等于一；这里余核本来就是零。一个是在商类别中变成零，另一个已经在通常模类别中为零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** $R\to M_a$ 的核是 $(x^a)$。映射 $R\to(x^a)$ 取乘 $x^a$，满射且核为 $(x^{m-a})$，故 $(x^a)\cong M_{m-a}$。同时对 $M_a,M_b$ 取这一步，(19.4) 中四个数 $a,b,m-a,m-b$ 只是换了次序，最小值不变。这与该自由分解的周期二相符；这里只比较指定对象的稳定映射维数。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 用奇偶统一记法，设 $u=d_Qs+sd_P$，而 $v:Q\to W$ 是分解映射，故 $vd_Q=d_Wv$。于是 $vu=d_W(vs)+(vs)d_P$，见证为 $vs$。若在另一侧复合分解映射 $w:V\to P$，由 $d_Pw=wd_V$ 得 $uw=d_Q(sw)+(sw)d_V$，见证为 $sw$。在余核侧，一旦某映射经有限自由模因子分解，无论先复合还是后复合，都经过同一个自由模。因此两边商掉的都是复合下保持的零映射，(19.3) 与复合相容。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** $d_j-d_{j-1}$ 依次为 $4,3,2,1,0$，说明至少长为 $1,2,3,4,5$ 的链分别有这么多条。相邻两项相减，并用至少长为 $6$ 的链数为零，所以长度恰为 $1,2,3,4$ 的链各一条，无长度 $5$ 的链。模为 $M_1\oplus M_2\oplus M_3\oplus M_4$，总维数 $1+2+3+4=10$，与 $d_5$ 一致。其中任何一块都不是投射，因为长度小于 $m=5$。若整个模投射，其直和因子必投射，矛盾。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** $T$ 是乘 $x$，$T^4=0$ 而 $T^3v=(x^3,0)\ne0$。在 $v,Tv,T^2v,T^3v$ 上，给出的 $\lambda$ 的取值为 $0,0,0,1$：特别 $\lambda(Tv)=0+1-1=0$。故公式中 $r=4$。逐项整理 $p$ 的四个系数得
$$
p(f,g)=f+x^2(g-\overline f)\quad\text{于 }M_4,
$$
其中 $\overline f$ 先模 $x^2$，而 $x^2$ 乘 $M_2$ 中元素时取任一多项式提升，结果与选择无关。$p(v)=1$，因此 $Rv$ 是一个直和因子。若 $p(f,g)=0$，先模 $x^2$ 得 $\overline f=0$，再得 $f=-x^2g$。反过来这样的对均在核中。所以 $\ker p=R(-x^2,1)$，第二坐标给出 $\ker p\simeq M_2$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 记 $B=M_5$。乘 $x^6$ 在 $B$ 上为零，乘 $x^2$ 的像是 $x^2B$、核是 $x^3B$。所以正奇次 Ext 为 $x^3B/0$，以 $x^3,x^4$ 为基；正偶次 Ext 是 $B/x^2B$，以 $1,x$ 为代表。正奇次 Tor 为 $B/x^2B$，正偶次 Tor 是 $x^3B/0$，代表相反。零次 Ext 是 $\ker(x^6:B\to B)=B$；零次 Tor 是 $B/x^6B=B$。两者的维数都是 $5$，和正次数的 $2$ 不同。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 第一个变量的有限直和可用各项自由分解的直和来解，因为有限直和逐项保持正合而且保留投射性。对第二变量的有限直和，Hom 和张量也都逐个分量展开。所得复形的微分不串分量，所以各次核、像及其商同样按有限直和拆开。这就把两个函子的计算归结到块对。对给定例子，按来源 $2,5,6$、目标 $1,4$ 排列的正次数维数矩阵为
$$
\begin{pmatrix}
1&2\\
1&1\\
0&0
\end{pmatrix},
$$
每项是 $\min(a,b,6-a,6-b)$。求和得到 $\dim_k\operatorname{Ext}^3_R(V,W)=\dim_k\operatorname{Tor}^R_2(V,W)=5$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 商映射的核是 $(x^a)R$，乘 $x^a$ 由 $M_{m-a}$ 给出其同构。对下一个关系模重复，块长又换回 $a$。长度不同的两个块作为向量空间就不同构；所以最小正周期为 $1$ 恰当 $2a=m$，其余为 $2$。

为证稳定范畴的结论，将两个不同块长记为 $u<v<m$。对任意 $f:M_u\to M_v$，$f(1)$ 必位于 $x^{v-u}M_v$；对任意 $g:M_v\to M_u$，$gf(1)$ 也被 $x^{v-u}$ 整除，因此常数项为零。若两块在稳定范畴同构，可以选 $f,g$ 使 $gf-\mathrm{id}_{M_u}$ 经有限自由模分解。由第19.3节的直接计算，这类映射在 $1$ 上的值落在 $x^{m-u}M_u$，常数项必须为零。然而 $gf(1)-1$ 的常数项为 $-1$。矛盾说明两块即使在稳定 Hom 中也不能互换。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 两例都有 $a=\ell=1$，所以零次的 $x$ 已为零，一、二次各剩一个生成元。$m=2$ 时 $s+t=0$，平方关系为 $\eta^2=\zeta$；消去 $\zeta$ 得 $k[\eta]$，其次数是一。$m=3$ 时 $s+t=1$，平方关系为 $\eta^2=x\zeta=0$，故为 $k[\eta,\zeta]/(\eta^2)$。第一个代数各次由 $\eta^n$ 张成，第二个代数的偶次由 $\zeta^j$、奇次由 $\eta\zeta^j$ 张成，因此维数逐次相同。但第一个代数的非零一次元素平方不为零，第二个代数所有一次元素平方均为零，保次数同构不能改变这一点。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** $a=3$ 时 $s=0,t=1$，提升在偶位置乘 $1$、奇位置乘 $x$；$a=4$ 时 $s=1,t=0$，两个乘数交换。两例皆有 $\ell=3$ 和 $\eta^2=x\zeta$，故
$$
\eta^4=x^2\zeta^2,\qquad \eta^5=x^2\eta\zeta^2\ne0,\qquad \eta^6=x^3\zeta^3=0 .
$$
更低次若为零，乘上适当的 $\eta$ 也会使第五次为零，所以最小零幂次数是 $6$。零次分别为 $k[x]/(x^3)$ 和 $k[x]/(x^4)$，维数不同；但正次数中，以 $x^i\zeta^j$ 或 $x^i\eta\zeta^j$ 的标签识别基，截断都在 $i=3$，乘积都由同一个平方关系决定。因此两种正次部分作为不含单位的分次代数同构，不能由此推出整个含零次代数同构。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 此处 $s=t=0$、$\ell=a=4$，所以 $\eta^2=\zeta$。将 $\zeta$ 消去后，$x^\ell\eta,x^\ell\zeta$ 两个关系已由 $x^4=0$ 蕴含，得到 $k[x,\eta]/(x^4)$，次数分别为零和一。特别 $\eta^2=\zeta\ne0$，它在 $P_2$ 上的循环值为 $1$，不是任何边界。这个提升只用恒等映射，只要 $1\ne0$ 就产生非零平方，没有除以 $2$，也没有引入奇元素恒反交换的约定，所以所有域的特征均适用。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** $m-a=3$，故 $\ell=3,s=3,t=0$。$E^1$ 是 $x^3M_6$，以 $x^3,x^4,x^5$ 为基，$x^3$ 自身不为零且无边界。这就是 $\eta$。$E^2=M_6/x^3M_6$，以 $1,x,x^2$ 为代表；$\eta^2$ 在第二次由 $x^3$ 表示，在此商却为零。乘 $\zeta$ 的提升是两步恒等，因此把 $E^1$ 的三个基元素逐个送到 $E^3$ 中同指数的基元素，核和余核都为零。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 在正次数的系数环 $k[x]/(x^\ell)$ 中，写 $p(x)=x^v u(x)$，$u(0)\ne0$，所以 $u$ 为单位。每取两次 $\eta$，便出现一个 $x^{s+t}\zeta$，于是
$$
\xi^n=x^{nv+\lfloor n/2\rfloor(s+t)}u(x)^n
\,\eta^{n\bmod2}\zeta^{\lfloor n/2\rfloor}.
$$
在任一正次数，最后那两个生成元的乘积恰是一个 $k[x]/(x^\ell)$-模生成元，系数的唯一关系是 $x^\ell=0$。乘单位不影响最低非零指数，故非零当且仅当 $nv+\lfloor n/2\rfloor(s+t)<\ell$。题中 $\ell=5,s+t=1,v=1$，前四个指数为 $1,3,4,6$。前三次均非零，第四次首次为零。即使特征为 $2$，$1+2x$ 仍是单位，结论不变。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** 展开合并得到
$$
\begin{aligned}
d_1(a|b|c)&=(ab|c)-(a|bc),\\
d_2(a|b|c|d)&=(ab|c|d)-(a|bc|d)+(a|b|cd).
\end{aligned}
$$
先加前端的 $1$ 再作 $d_2$，所得为 $(a|b|c)-(1|ab|c)+(1|a|bc)$；另一项 $s_0d_1$ 恰为 $(1|ab|c)-(1|a|bc)$。相加是原元素。对 $k[t]$，先左乘 $t$ 再作用 $s_0$ 于 $(1|1)$，得到 $(1|t|1)$；交换这两个操作得到 $(t|1|1)$。它们在三个多项式因子的张量积内是两个不同的单项式，所以 $s_0$ 一般不左 $A$-线性。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** 代数交换，零次就是 $A$，在任意特征下基为 $1,x$，一次无内导子需要商掉。导子由 $D(x)=a+bx$ 决定，关系 $x^2=0$ 要求 $2xD(x)=2ax=0$。反过来，从 $k[X]$ 到 $A$ 用 $D(f)=f'(x)(a+bx)$ 定义相对于求商映射的导子。若 $2ax=0$，则对任意多项式 $h$ 有 $D(X^2h)=2x h(x)(a+bx)+x^2D(h)=0$，故它下降到商。特征不为 $2$ 时 $a=0$，一次基是 $x\mapsto x$；特征为 $2$ 时 $a,b$ 任意，一次基为两个导子 $x\mapsto1$ 及 $x\mapsto x$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** 乘积映射把 $e$ 送到 $\sum_i E_{ii}=1$。对 $a=E_{uv}$，左式只在 $i=v$ 项保留 $E_{u1}\otimes E_{1v}^{\mathrm{op}}$；右式先在反代数相乘，第二因子实际是 $E_{1i}E_{uv}$，只在 $i=u$ 项保留同一张量。由线性性得到所述恒等式。取 $\sigma(a)=(a\otimes1)e$；显然与左作用相容，而
$$
(1\otimes b^{\mathrm{op}})\sigma(a)
=(a\otimes1)(1\otimes b^{\mathrm{op}})e
=(ab\otimes1)e
=\sigma(ab),
$$
故也与右作用相容。$\mu\sigma(a)=a$，因此 $A$ 是自由 $A^e$-模 $A^e$ 的直和因子，是投射模。任何系数 $M$ 的正次 Ext 随即为零。零次取 $M=A$ 时是中心：与所有 $E_{ii}$ 交换迫使矩阵对角，再与 $E_{ij}$ 交换迫使各个对角项相等，故为 $k\cdot I_r$（$r=1$ 时已经如此）。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** 若基三元组中某一项是 $1$，代入 (22.2) 时要么 $b$ 的输入含 $1$，要么有两项同值反号；逐个看第一个、第二个和第三个位置的 $1$，抵消项分别是头两项、中间两项、末两项。剩下 $(x,x,x)$ 上，两个合并项因 $x^2=0$ 为零，外端给 $x\cdot1-1\cdot x=0$。故 $b$ 为循环。若 $c$ 为任何一次上链，写 $c(x)=c_0+c_1x$，则 $(\delta c)(x,x)=xc(x)+c(x)x=2c_0x$，没有常数项，不可能等于 $b(x,x)=1$。特征为 $2$ 时，上一题的导子 $D(1)=0$、$D(x)=1$ 存在。由杯积公式，$D\smile D$ 在 $(x,x)$ 上为 $1$，含单位的位置为零，所以正等于 $b$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** Leibniz 公式逐次给
$$
D(u^3v^2)=3u^2v^2D(u)+2u^3vD(v)=3u^2v^4+2u^4v.
$$
一般在单项式 $u^i v^j$ 上同样先对两块分别求导，所以两个生成元的取值已唯一确定所有多项式上的值。反向，算子 $v^2\,\partial/\partial u+u\,\partial/\partial v$ 是两个导子的 $A$-线性组合，因 $A$ 交换仍满足 Leibniz 法则，且正给指定值。任意另两种取值也可用它们替代这两个系数，故没有约束。特征为 $2$ 时上式的第二项消失，但 $D(v)=u\ne0$，导子仍非零。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** $\Phi_2(e_u\wedge e_v)=(1|u|v|1)-(1|v|u|1)$。其微分展开为
$$
 (u|v|1)-(1|uv|1)+(1|u|v)
 -(v|u|1)+(1|vu|1)-(1|v|u).
$$
两项中间合并因 $uv=vu$ 相消。记 $u_L$、$u_R$ 为 $S$ 中分别从左、右因子来的 $u$，$v_L$、$v_R$ 同理。剩余四项是
$$
(u_L-u_R)(1|v|1)-(v_L-v_R)(1|u|1)
=\Phi_1\partial(e_u\wedge e_v).
$$
例如 $(1|v|u)$ 是 $u_R$ 作用于 $(1|v|1)$，不是 $u_L$。在目标双模 $A$ 里两种作用才取为同一个乘法。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 按 $x,y,z$ 顺序，导子取值排成两行 $(x,0,y)$ 与 $(0,1,z)$。分别在列对 $(x,y)$、$(x,z)$、$(y,z)$ 上取二阶子式，得到 $x,xz,-y$，故所求类是
$$
x\,\partial_x\wedge\partial_y+xz\,\partial_x\wedge\partial_z-y\,\partial_y\wedge\partial_z.
$$
反向交换两行，所有系数取负。在特征为 $2$ 时取负等于原值，所以这两个一次类的乘积顺序不再影响所得类；其一次平方仍为零，因为相同的两行给零行列式，而不是因为符号的原因。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** $f(x+t)$ 的一次项系数是 $D(f)$，这直接从二项式定理得到。计算 $f(x+t)g(x+t)$ 的二次项系数给
$$
H(fg)=fH(g)+D(f)D(g)+H(f)g .
$$
代 $c=-H$ 进一次微分便得 $(\delta c)(f,g)=D(f)D(g)=(D\smile D)(f,g)$。只取多项式的系数和乘积，没有除以 $2$；故特征为 $2$ 时完全相同，此时 $-H=H$。而 $(D\smile D)(x,x)=1$，确实不是零上链。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 这次 $\ell_u=u_L-u_R$ 在 $M$ 上作用为 $-1$，$\ell_v=v_L-v_R$ 作用为零。用 $e_u,e_v$ 的顺序给一次项取坐标，再用 $e_u\wedge e_v$ 给二次项取坐标，上链复形为
$$
k\xrightarrow{\,m\mapsto(-m,0)\,}k^2
 \xrightarrow{\,(a,b)\mapsto-b\,}k.
$$
首箭头单射、末箭头满射，中间的核恰是首箭头的像；大于二次项也全为零。所以所有次数的 Hochschild 上同调都为零。对于 $M=A$，左右都作用为通常乘法，两个坐标差全为零，故得到的是零微分而不是上面的正合复形。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 预复合 $\Phi_2$ 将 $F$ 送到在基 $e_u\wedge e_v$ 上值为 $h=F(u,v)-F(v,u)$ 的 Koszul 上链；短复形微分为零，而且这个预复合在上同调上是同构，因此 $h$ 唯一决定类。上链
$$
(g_1,g_2)\longmapsto h\,(\partial_u g_1)(\partial_v g_2)
$$
是中心系数乘两个导子的杯积，故为循环；它在 $(u,v)$ 和 $(v,u)$ 的取值差正是 $h$，所以代表同一类。对称循环的 $h=0$，必为边界。反之，仅知对称不保证闭合：记 $f_0(g)=(\partial_u g)(0,0)$，对称上链 $F_0(g_1,g_2)=f_0(g_1)f_0(g_2)\cdot1$ 满足 $(\delta F_0)(v,u,u)=v$，因为其余三项均为零。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**练习 24.1 解答。** 公式 (24.1) 给 $b(1[x|y])=x[y]-1[xy]+y[x]$ 和 $b(1[y|x])=y[x]-1[yx]+x[y]$，两式因 $xy=yx$ 相等，故其差为循环。两条链分别送到 $\tfrac12dx\wedge dy$ 与 $\tfrac12dy\wedge dx$。取差，由外积的交替性得 $dx\wedge dy$，正是两变量所给的二次形式基向量。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**练习 24.2 解答。** $B(y[x])=1[y|x]-1[x|y]$。施加 $J_2$ 得 $\tfrac12dy\wedge dx-\tfrac12dx\wedge dy=dy\wedge dx$，而 $d_{\mathrm{dR}}(y\,dx)=dy\wedge dx$。若不除以阶乘，两项反而都贡献一整份 $dy\wedge dx$，总值是外微分的两倍。归一消去的是循环轮换对系数的重复计数，不是把两个不同的形式强行视为相同。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**练习 24.3 解答。** 由第二十三章的对角线 Koszul 比较，和对角线代数作张量后，二次 Koszul 复形的微分为零，基向量 $e_x\wedge e_y$ 生成一个自由秩一的二次群；其在正规化 bar 中的像正是 $1[x|y]-1[y|x]$。比较是在分解层的同伦等价，故不受特征二影响，这个同调类非零。可是未归一的形式映射给 $dx\wedge dy-dy\wedge dx=2\,dx\wedge dy=0$。外积的交替性仍在，不过这里的标量 $2$ 成了零，因此不能用该映射替代坐标分解。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**练习 24.4 解答。** 定理 24.2 把诱导的 $B$ 识别为 $d_{\mathrm{dR}}:A\to A\,dx$，故 $x^{-1}$ 送到 $-x^{-2}dx$。对任意 Laurent 多项式，可逐项求导；输出中 $x^{-1}$ 的系数只能由 $x^0$ 那一项产生，但常数的导数是零。所以 $x^{-1}dx$ 不在像中，即使形式 $x^{-1}dx$ 本身在一维代数上一定是闭的。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**练习 24.5 解答。** 在二次没有轮换负号，$N_2(a,b,c)=(a,b,c)+(c,a,b)+(b,c,a)$。去掉末合并面的 $b'_2$ 给
$$
(ab,c)-(a,bc)+(ca,b)-(c,ab)+(bc,a)-(b,ca).
$$
另一边先取 $b_2(a,b,c)=(ab,c)-(a,bc)+(ca,b)$；$N_1=1+t_1$，且 $t_1(d,e)=-(e,d)$。因此再添这三项各自的「交换并反号」，得到 $-(c,ab)+(bc,a)-(b,ca)$。完全一致，没有将 $ca$ 误作 $ac$。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**练习 25.1 解答。** 对 $A=k$，有 $\bar A=0$，故正规化链只有 $C_0=k$，且 $b,B$ 都为零。$CC^-$ 的第 $n$ 次有且仅有在 $n=-2j$、$j\ge0$ 时出现基向量 $1u^j$，故同调正是每个非正偶次数的一份 $k$，其余为零。局部化后可以取任意整数 $j$，所以 $HP_n(k)=k\,u^{-n/2}$ 若 $n$ 是偶数，并在奇数次数为零。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**练习 25.2 解答。** $\alpha=d_{\mathrm{dR}}(xy)$ 闭，$\omega$ 是二变量中的二形式，外微分也为零；两者作为形式都非零。定理 25.2 的第零层没有边界，所以各为非零负循环类。乘 $u$ 后，
$$
u\alpha=D(xy),\qquad
u\omega=D\bigl((x^4y^2/4)\,dy\bigr).
$$
第二式中对 $y$ 求导的项再次外积 $dy$ 时消失，剩余对 $x$ 的导数恰是 $x^3y^2 dx\wedge dy$。原像均在 $u^0$ 层，边界到了 $u^1$ 层；这不意味着原先的两个第零层类已为零。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**练习 25.3 解答。** 有 $\theta=3\,dx/x+d_{\mathrm{dR}}(-x^{-1}+x^3/3)$，所以在混合复形模型里
$$
u\theta=3u\,dx/x+D(-x^{-1}+x^3/3).
$$
这在 $HC^-_{-1}$ 保留 $3u[dx/x]$，非零；后项显示无留数部分如何成为边界。局部化后，第零层的 $\theta$ 对应 $HP_1$ 的 de Rham 类 $3[dx/x]$，仍非零。具有非零留数的形式并未被局部化杀掉，只有恰当形式的相应部分被杀掉。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**练习 25.4 解答。** $D(eu^j)=fu^{j+1}$，而 $D(fu^j)=0$。在完成复形的 $j\ge0$ 中，全部 $e$ 层都不是循环，每个正幂 $fu^j$ 都有原像 $eu^{j-1}$，故只剩 $f$ 对应的一份 $HC^-_1(M)=k$，其余次数为零。局部化以后 $u^{-1}e$ 成为合法原像，且 $D(u^{-1}e)=f$，此时连第零层的 $f$ 也成为边界，周期同调全零。虽然 $b=0$，$uB$ 仍然配对并消去了原有的两种基方向。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**练习 25.5 解答。** $d_{\mathrm{dR}}(x^m)=m x^{m-1}dx$；不同的指数给不同的输出项。它在 $p\mid m$ 时为零，其余 $m$ 是单位。所以 $H^0=\ker d_{\mathrm{dR}}=k[x^p]$。在目标中，幂次 $j$ 的 $x^jdx$ 可由 $x^{j+1}$ 积分得到，除非 $p\mid j+1$。因此 $H^1$ 的 $k$-基为 $\{x^{pr-1}dx:r\ge1\}$，也可写作 $k[x^p]\,x^{p-1}dx$。Euler 收缩公式本身没有失效，但当总权重是 $p$ 的倍数时，不能除以该权重。第二十四章的混合比较还用了 $1/n!$；当前未给出正特征下替代它的混合复形比较，因此不能由这些 de Rham 群直接套用定理 25.2。这个限制不妨碍刚才的 de Rham 复形计算。

</div>

## 第二十六章

[返回章末习题](26_tensor_algebra_hochschild_and_cyclic_words.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 四个切口为 $c_0=1\otimes xyx$、$c_1=x\otimes yx$、$c_2=xy\otimes x$、$c_3=xyx\otimes1$。标记第一个 $x$、中间 $y$、最后一个 $x$ 的边界依次为 $c_1-c_0,c_2-c_1,c_3-c_2$。把三条边界各取系数 $1$ 相加即得 $c_3-c_0$；可逐次看最后一个非零切口证明这些系数是唯一的。乘法箭头 $\mu$ 将所有切口都送到 $xyx$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 四个词按旋转分成 $\{xx\},\{xy,yx\},\{yy\}$。零次余核有基 $[xx],[xy],[yy]$，其中 $[yx]=[xy]$。一次核（用右字母接成词识别链）有基 $xx,xy+yx,yy$。三个轨道的支撑互不相交，每个轨道上的余核和不变量都恰是一维，故两者维数都为三。一次中混合轨道的向量并不是随便选其中一个词。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 旋转 $j$ 位在 $m$ 个位置上分解成 $\gcd(m,j)$ 个循环；词若保持不动，同一循环内各位置字母须相同，故该旋转固定 $d^{\gcd(m,j)}$ 个词。将「某旋转固定某词」的成对数据按词的轨道分组：长度 $\ell$ 的轨道有 $\ell$ 个词，每词被 $m/\ell$ 个旋转固定，合计恰为 $m$。所以总数除以 $m$ 就是轨道数。$d=2,m=4$ 时四项固定数分别为 $16,2,4,2$，得 $(16+2+4+2)/4=6$。这不是在 $k$ 中除以 $4$，对特征二也仍是六个轨道。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 三处标记给出 $xyy\otimes x,\ yyx\otimes x,\ yxx\otimes y$；接上被标记字母得到 $xyyx+yyxx+yxxy$。其各项的末位移到首位后，分别得到 $xxyy$、$xyyx$、$yyxx$。相减留下 $yxxy-xxyy$。原正规化链边界为 $y\cdot xxy-xxy\cdot y$，也正是这个交换子。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 在基 $(xy,yx)$ 下，$1-\rho$ 的矩阵为 $\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$，在特征二四个系数都是 $1$。它的核和像在这一例都由 $xy+yx$ 张成；核中这个非零向量定义一个非零一次类，因为没有次数二的链。作为零次链，它同时在像内，故给出的零次类是零；也可用 $[yx]=[xy]$ 写成 $2[xy]=0$。

</div>

## 第二十七章

[返回章末习题](27_cyclic_norm_and_word_periodicity.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 四项为 $xyxy,yxyx,xyxy,yxyx$，所以 $B'(xyxy)=2(xyxy+yxyx)$。轨道长 $\ell=2$、重复数 $s=2$。特征零时 $s$ 非零，$HP_0$ 从该轨道得零；特征二时 $s=0$，得一维，由零次轨道余核中的 $[xyxy]$ 表示。两种情形的 $HC^-_1$ 都有一维，由 $xyxy+yxyx$ 代表，因为次数 $1$ 不收到负幂上的边界。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 在基 $(xy,yx)$ 下，$b=1-\rho$、$B'=1+\rho$；在特征二二者都是 $\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$。对每个矩阵，核与像都是 $k(xy+yx)$，故在周期复形的每个次数都有入射像等于出射核。这一轨道的 $\ell=2$ 在域内为零，但 $m/\ell=2/2=1$ 是整数重复次数，取到 $k$ 中不为零；周期同调因此没有留下任何类。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 两个轨道的 $\ell$ 都是 $1$，且 $b=0$。在 $x^3$ 上，$s=3$ 在域中为零，所以 $B'=0$：负循环在所有 $n\le1$ 次非零，周期循环在所有整数次非零，都是一维。对应偶次 $n=-2j$ 用 $u^j x^3$ 在原零次的拷贝，奇次 $n=1-2j$ 用其一次拷贝；负循环限 $j\ge0$，周期循环允许任意整数 $j$。在 $x^4$ 上，$4=1$ 在域中，$B'$ 是同构，故周期同调全为零；负循环只留下 $u^0$ 的一次拷贝 $x^4$，总次数为 $1$。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 令 $E=k[O]$。在普通循环商里，总次数 $0,1$ 分别是 $u^0E_0,u^0E_1$，次数 $-1$ 为零，因为只有 $uE_1$ 会到那里，已被模掉。由次数 $1$ 到 $0$ 的箭头为 $b$，故 $HC_0(O)=E/\operatorname{im}b\cong k$，对应任一单词的余核类。周期复形没有模掉次数 $-1$ 的 $uE_1$；若 $s\ne0$，从次数 $0$ 的出射 $uB'$ 在模掉 $\operatorname{im}b$ 后非零，$\ker B'=\operatorname{im}b$，故没有周期零次类。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 可取代表与大小 $xxxx:1,\ xxxy:4,\ xxyy:4,\ xyxy:2,\ xyyy:4,\ yyyy:1$。这些轨道不同：含一个 $y$ 与含三个 $y$ 分开，两个 $y$ 又可相邻或交替；大小之和 $1+4+4+2+4+1=16$ 确认已覆盖。重复次数为 $4,1,1,2,1,4$，在特征二中恰有三个轨道的重复次数为零，所以任意 $HP_n$ 在长度四为三维。$HC^-_1$ 保留每个轨道的一次和，$HC_0$ 保留每个轨道的一个零次余核类，故二者在长度四都为六维。

</div>

## 第二十八章

[返回章末习题](28_chevalley_eilenberg_resolution_and_pbw_filtration.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 六项为
$$
ax\otimes y\wedge z-ay\otimes x\wedge z+az\otimes x\wedge y
-a\otimes[x,y]\wedge z+a\otimes[x,z]\wedge y-a\otimes[y,z]\wedge x .
$$
用平凡右系数张量后，第一行系数中的 $x,y,z$ 经增广全为零。剩下的二次微分用 $d(u\wedge v)=-[u,v]$，结果为 $[[x,y],z]-[[x,z],y]+[[y,z],x]$；由反对称性和 Jacobi 恒等式等于零。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 微分作用给 $XY-YX=0$。这条闭链的多项式次数为一，外积次数也为一，总度 $m=2$。$h(X\otimes f)=1\otimes e\wedge f$，$h(Y\otimes e)=1\otimes f\wedge e=-1\otimes e\wedge f$。所以 $h/m$ 给 $1\otimes e\wedge f$，再微分就是原链。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 微分为 $x\otimes y-y\otimes x-1\otimes z$。前两项各有一个 PBW 因子和一个外积因子，总度二；第三项只有一个外积因子，总度一。输入的 PBW 次数是零，输出前两项的 PBW 次数却是一，且二者在第一次外积的不同基方向不能相消。因此只用 PBW 次数不保持过滤；加上外积次数以后才两项同层、一项降层。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 令 $U(F):U(\mathfrak g)\to U(\mathfrak h)$ 为诱导代数映射；次数 $q$ 取 $a\otimes x_1\wedge\cdots\wedge x_q\mapsto U(F)(a)\otimes F(x_1)\wedge\cdots\wedge F(x_q)$。它保持乘法项，因为 $U(F)(a x_i)=U(F)(a)F(x_i)$；也保持括号项，因为 $F([x_i,x_j])=[F(x_i),F(x_j)]$。两边增广都在李代数生成元上为零，故与增广相容。若将目标视作沿 $U(F)$ 限制得到的左 $U(\mathfrak g)$-模，这个映射是模线性的；不用假定 $F$ 可逆。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 用平凡右 $U(\mathfrak g)$-模 $k$ 张量后，所有包络代数的左系数都经增广评价，故乘 $x_i$ 的项消失。一阶链群为 $\mathfrak g$，到零次的微分为零；从二次来的微分为 $x\wedge y\mapsto-[x,y]$，像恰为全部括号的线性张成 $[\mathfrak g,\mathfrak g]$。因此第一 Tor 为 $\mathfrak g/[\mathfrak g,\mathfrak g]$，即令每个括号成为零后的商李代数的底层向量空间。

</div>

## 第二十九章

[返回章末习题](29_lie_algebra_cohomology_products_and_coefficients.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** 由给定括号，$\bigwedge^2\mathfrak{sl}_2\to\mathfrak{sl}_2$ 的括号映射将三个基外积送到 $2e,-2f,h$，是同构。平凡系数的 $d^1$ 是它的负对偶，所以也是同构。微分的复合为零，故从二次到三次的微分在 $d^1$ 的整个像上为零，因此自身为零。$d^0=0$，且 $C^3$ 一维、没有更高的项，于是 $H^q$ 在 $q=0,1,2,3$ 的维数依次为 $1,0,0,1$，之后全零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 公式 (29.1) 没有括号项，作用项正是 $\lambda\wedge(-)$。取 $v\in\mathfrak g$ 使 $\lambda(v)=1$，按 $v$ 缩并满足 $\iota_v(\lambda\wedge\omega)+\lambda\wedge\iota_v\omega=\omega$，所以 $\iota_v$ 是收缩同伦，每个闭链都为边界。若 $\lambda=0$，则微分为零，所有外幂原样保留；此时不能取 $\lambda(v)=1$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 一次类的每个两两乘积为零：两个平方各自为零，而 $[a][b]=[a\wedge b]=0$。故由一次类生成的代数没有正的二次部分，不能生成非零的 $H^2$。按行取 $[a],[b]$，按列取 $[a\wedge c],[b\wedge c]$，用三次生成元 $[a\wedge b\wedge c]$ 识别值域为 $k$，得到矩阵 $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$；对角项因重复因子为零，非对角项由外积换序的符号确定。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 将系数固定为基标量，微分为 $d_0+\lambda a\wedge(-)$，其中 $d_0$ 是平凡系数的微分。于是 $1\mapsto\lambda a$；$a\mapsto0,\ b\mapsto\lambda a\wedge b,\ c\mapsto-a\wedge b+\lambda a\wedge c$；二次的 $a\wedge b,a\wedge c$ 均送到零，而 $b\wedge c\mapsto\lambda a\wedge b\wedge c$。由于 $\lambda\ne0$，三个微分的秩为 $1,2,1$。一次微分的核是 $k a$，正是第一张图的像；二次微分的核由 $a\wedge b,a\wedge c$ 张成，正是一次微分的像；末张图满，第一张图单射，故所有上同调均为零。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 一个平凡系数闭链 $\omega$ 在商模中乘 $\overline m_1$，可提升为 $\omega\otimes m_1$。公式 (29.1) 对它给 $(d_0\omega)\otimes m_1+(a\wedge\omega)\otimes m_0$，前项为零，故连接映射为左乘 $[a]$。在一次，$[a]$ 的像为零，$[b]$ 的像 $[a\wedge b]$ 也因 $dc=-a\wedge b$ 为零。从二次到三次，$[a\wedge c]$ 的像为零，而 $[b\wedge c]$ 的像为非零的 $[a\wedge b\wedge c]$，因此后一个连接映射满且秩一。

</div>

## 第三十章

[返回章末习题](30_cartan_eilenberg_resolutions_and_composite_derived_functors.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 马蹄引理对分解每个次数给一个直和，故逐项确实分裂。若在复形范畴中有分裂，即中间分解到右分解的投影有链映射截面，对它们取 $H^0$ 就会得到原来的满射 $\mathbb Z/4\to\mathbb Z/2$ 的截面。这是不可能的：右边非零元的所有提升都是模四奇数，阶为四；而一个群同态必须把阶为二的元素送到阶整除二的元素。故逐项分裂不能替换为复形分裂。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 若 $F$ 正合，则 $R^qF=0$ 对 $q>0$，故只留 $q=0$ 的一行，所有 $d_r$（$r\ge2$）因负次数或零行消失。总次数 $n$ 唯一的滤过商就是 $R^nG(F(A))$，得到 $R^n(GF)(A)\cong R^nG(F(A))$。若 $G$ 正合，则 $R^pG=0$ 对 $p>0$，只留 $p=0$ 的一列；同理得到 $R^n(GF)(A)\cong G(R^nF(A))$。两种情况均无附加的扩张问题，因为每个总次数只含一层。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 写左伴随为 $L:\mathcal B\to\mathcal A$，令 $I$ 为 $\mathcal A$ 中的注入对象。对单态 $B'\hookrightarrow B$ 和箭头 $B'\to F(I)$，由伴随得到 $L(B')\to I$。正合性保证 $L(B')\hookrightarrow L(B)$ 仍是单态，注入性给延拓 $L(B)\to I$。再用伴随回到 $\mathcal B$，便得到所需延拓 $B\to F(I)$。所以 $F(I)$ 注入；计算任何左正合 $G$ 的高阶导出时，注入对象可用只有零次一项的分解，故 $R^{p>0}G(F(I))=0$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 横向先取上同调时，$p=1$ 的 $c\mapsto b$ 为恒等，因此该列消失；只有 $(0,1)$ 的 $[a]$ 与 $(2,0)$ 的 $[z]$ 留在 $E_1$，且 $d_1=0$。总微分为 $Da=-b$、$Dc=b+m z$，所以 $a+c$ 在保持 $p=0$ 领头项不变的前提下消去 $p=1$ 的边界，并有 $D(a+c)=m z$。故 $d_2([a])=m[z]$。复形只在总次数一、二有项；稳定页只有 $(2,0)$ 的 $\mathbb Z/m$，故 $H^1=0$、$H^2=\mathbb Z/m$。把总微分按基 $(a,c)$ 到 $(b,z)$ 写出，矩阵为
$$
\begin{pmatrix}-1&1\\0&m\end{pmatrix}.
$$
第一行可消去，剩乘 $m$，直接验证核与余核。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 增广 $K^q\hookrightarrow J^{0,q}$ 与横向微分交换，且其像被纵向微分杀掉。应用 $G$ 后仍如此，给出从 $GK^\bullet$ 到总复形的链映射；由定理的另一种读法，它诱导总上同调的识别。边缘映射先在总闭元上只保留 $p=0$ 项，再取横向上同调。若闭元来自 $G(Z^nK)$，其增广在 $G(Z^{0,n})$ 中，水平取类就是整条分解的商箭头到 $G(W^{0,n})$。由于 $G$ 左正合，$G(H^n(K))$ 正是 $G(W^{0,n})$ 的纵向零次循环；该箭头因此就是 $G(Z^nK\to H^n(K))$。换一个 $GK$ 的闭元代表只加由 $B^nK$ 产生的边界，其像为零，故公式在上同调上良定义。

</div>

## 第三十一章

[返回章末习题](31_group_extension_spectral_sequence_and_five_term_transgression.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 对 $Q$-模，平均算子为 $x\mapsto |Q|^{-1}\sum_{q\in Q}qx$，像在不变量中。若一个满射目标中的 $y$ 由 $Q$ 固定，先任取提升 $x$，平均后的 $x$ 仍映到 $y$，故取不变量保持满射；左正合性本来成立，因此它正合。$H^p(Q,L)=0$ 对 $p>0$。所以谱序列只留 $p=0$ 列，每个总次数只有一层，得到 $H^n(E,M)\cong H^n(N,M)^Q$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 用 $|N|^{-1}\sum_{n\in N}n$ 同样可以将固定元的任意提升改成 $N$-固定提升，故取 $N$ 不变量正合。它的值本来是 $Q$-模，在模范畴中检验短正合只需检验底层箭头；平均得到的满射足以证明 $F$ 正合。于是 $H^q(N,M)=0$ 对 $q>0$，只留 $q=0$ 一行，得到 $H^n(E,M)\cong H^n(Q,M^N)$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 平凡系数下 $H^1$ 正是同态到 $\mathbb F_p$ 的加法群。若 $E=C_{p^3}=\langle t\rangle$，核 $N=\langle t^p\rangle$；对任意同态 $\phi$，$\phi(t^p)=p\phi(t)=0$，所以限制零。在分裂积中，任意 $\psi:N\to\mathbb F_p$ 均可与第一坐标投影复合，得到延拓，故限制满。于是由五项正合列，前者的 $d_2$ 单射且两边一维，后者的 $d_2$ 为零。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 行、列均按 $0,1,2$ 排列，进位表为
$$
\begin{pmatrix}
0&0&0\\
0&0&1\\
0&1&1
\end{pmatrix}.
$$
若是 $(\delta u)(a,b)=u(b)-u((a+b)_3)+u(a)$，在中间列上求和：第一项给 $3u(1)=0$，后两项因 $a\mapsto(a+1)_3$ 为置换而相消。但进位表的中间列之和为 $1$，矛盾。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 因 $p$ 为奇数，$|Q|=2$ 在 $\mathbb F_p$ 中可逆，依练习 31.1，只需取 $H^1(C_p,k)$ 的 $C_2$ 不变量。对一次同态 $\phi$，求逆把其生成元的值从 $\phi(t)$ 送到 $\phi(t^{-1})=-\phi(t)$；唯一固定值为零。故 $H^1(E,k)=0$。第二页第一下标大于零的列已经全部为零；特别没有从一次不变量出发的非零传递。消失发生在取商群不变量那一步。

</div>



## 第三十二章

[返回章末习题](32_hochschild_insertions_and_minimal_a_infinity_coordinates.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 复合的线性部分恒等，二元部分 $F_2+G_2$ 必须为零，故 $G_2=-F_2$。元数三的 $(FG)_3$ 由四种分块给
$$
F_3+F_2(G_2,1)+F_2(1,G_2)+G_3 .
$$
它必须为零，所以 $G_3=-F_3+F_2(F_2,1)+F_2(1,F_2)$。由于这些坐标分量次数全为零，分块不另生换位符号。反向的 $(GF)_3$ 是 $G_3+G_2(F_2,1)+G_2(1,F_2)+F_3$，代入后同样全部抵消。二元部分 $G_2+F_2$ 也为零，符合恒等映射在元数大于一处的投影。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 未平移前各输入次数为零，所以它们移入 $W$ 后次数为 $-1$。二上链的移位映射 $c$ 为次数一；在 $b_2\circ c$ 中第二个插入要越过一个 $sa$，所以相差负号。$c\circ b_2$ 同样如此。两映射均为奇次，交换子取加法。去掉输出的 $s$，所得四项为
$$
q(a,b)c_0-aq(b,c_0)+q(ab,c_0)-q(a,bc_0),
$$
其中用 $c_0$ 表示第三个元素，以免与二上链的移位映射混淆。这正是通常 Hochschild 微分的负号。若 $q(a,b)=ab$，代入后出现两份 $(ab)c_0$ 与负的两份 $a(bc_0)$，由结合律相消，故它是闭上链。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** $h$ 的次数为零，因为 $sx$ 的次数是 $-1$，$su$ 的次数是 $-2$。对题给三元组，$b_2$ 先作用所得 $x^2$ 和 $xy$ 都为零；而先作用 $h$ 仅前两个输入有贡献。于是
$$
(\delta h)(sx,sx,sy)=b_2(su,sy)=-s(uy),
$$
因 $uy$ 在该代数中非零，所以这一读数确实非零。令 $F_1=1,F_2=h$，其它分量为零，构成余代数同构 $F$。定义 $B=F^{-1}b_2F$，它的平方为零。用 $FB=b_2F$ 的元数三公式，得到 $b_3=\delta h$。因此这个结构的上述三元读数不为零，但 $F$ 与严格二元结构直接同构；非零读数在此只是一个非零边界。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 若 $F$ 是同构，则 $B'=FBF^{-1}$。因 $F^{-1}$ 不增长词长，而 $B$ 在长度小于 $r$ 上全为零，$B'$ 在这些长度上也全为零。对正好长度 $r$ 的词，$F^{-1}$ 的所有非线性分量都只会给更短的词，经过 $B$ 后全部消失。留下的部分是对各输入分别作用 $F_1^{-1}$，再施 $b_r$；结果长度一，最后的 $F$ 只作用 $F_1$。故 $b'_r=F_1 b_r(F_1^{-1})^{\otimes r}$。它不可能为零，因为 $F_1$ 可逆。不必限制任何低阶坐标分量，原因正是连原二元项也为零，低阶坐标改变没有可与之组合的低阶运算。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 最小结构的一元微分为零，故在线性项处“上同调同构”就是分次向量空间同构。元数二的 $FB=B'F$ 给 $F_1 b_2=b'_2(F_1\otimes F_1)$。将目标空间用 $F_1^{-1}$ 识别回源空间，并逐输出和全部输入相应地运输其分量，即可把 $b'_2$ 换成 $b_2$；同时式 (32.1) 的插入在这种零次线性换元下不改变，所以 Hochschild 微分和类空间也已被同一识别搬回。运输后的态射是线性项为恒等的 $\widetilde F$。应用 (32.4) 在 $r=3$ 的结论，三元差恰是 $-\delta\widetilde F_2$，故两个类相同。先由元数二建立识别，是比较元数三的前提。

</div>

## 第三十三章

[返回章末习题](33_a_infinity_arity_extensions_and_hochschild_obstructions.md#习题)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 若先做元数 $j$ 的操作、再做元数 $i$ 的操作并投到长度一，所需输入数是 $i+j-1$。元数四只有 $(i,j)=(2,3),(3,2)$，故是 $\delta b_3$。元数五有 $(2,4),(3,3),(4,2)$，故为 $\delta b_4+b_3\circ b_3$。元数六有 $(2,5),(3,4),(4,3),(5,2)$，所得式确为 $\delta b_5+b_3\circ b_4+b_4\circ b_3$。若 $\delta b_3=0$，作为余导子的交换子 $b_2 b_3+b_3 b_2$ 整体为零，因为它只有元数四的长度一分量。于是 $b_2 b_3^2=-b_3 b_2 b_3=b_3^2 b_2$；将这个等式投到元数六的长度一项，得到 $\delta(b_3\circ b_3)=0$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 在 $x^{\otimes5}$ 上皆为次数零的前缀，所以三个插入位置都不另带号。内层产生的 $y$ 依次在外层的第一、第二、第三位，故 $b_3\circ b_3$ 的值为 $(A+B+C)z$。对其它基词，若有 $z$，它不是任何非零内层输入的一部分，且若留在外层仍使该外层项为零。若有 $y$ 且内层不接触它，内层的非零运算要么产生额外的 $y$，要么产生 $z$；外层两种都不接受。若内层接触原有的 $y$ 并且非零，内层输出为 $z$，外层还是零。因此这个平方分量只要在全 $x$ 上检查即可。

由 $b_2=0$，四元方程无任何可用于修正的项，故有延拓必有 $A+B+C=0$。在此条件下 $b_3\circ b_3$ 全为零，$b_3$ 的平方作为余导子也全为零，所以令各更高项为零便得到延拓。以上推导在特征二仍适用，因为三项没有预设的异号。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** $n$ 个输入的总次数是 $-n$，若一次映射 $b_n$ 非零，输出次数 $1-n$ 必为 $-1$，因此 $n=2$。同理，$F_j$ 次数零，如果非零，输出次数 $-j$ 只能是 $-1$，故 $j=1$。去平移后向量空间集中在次数零，$b_2^2=0$ 的长度一分量就是普通结合律：作用在第二位置须跨过一个次数 $-1$ 的元素，故所得两个括号式的号相反。态射条件退成线性项保持乘法，可逆时就是通常的结合代数同构，仍不要求单位条件。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 由 $F$ 的可逆性，所求结构就是 $B=F^{-1}b_2F$。在三个输入上，左端 $FB$ 投到长度一给 $b_3+h\circ b_2$；右端给 $b_2(h,1)+b_2(1,h)$，故 $b_3=\delta h$。在四个输入上，左端仍只有两种可见的输出长度，给 $b_4+h\circ b_3$；右边要先拼成两个块，且每块长度不超过二，只可能是 $(2,2)$，给 $b_2(h,h)$。于是
$$
b_4=b_2(h,h)-h\circ b_3 .
$$
最后 $B^2=F^{-1}b_2^2F=0$，把此式投到元数五就是 $\delta b_4+b_3\circ b_3=0$。这里四元补偿不靠猜测，而由同一次换坐标的四输入分块确定。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 所给映射次数确为一；含次数一输入的词若再升一次，就不可能落到 $W^0$ 或 $W^1$，所以次数本身迫使其它基词上为零。任何非零内层运算的输出都在 $W^1$，因而外层一定为零，即 $b_3\circ b_3=0$。于是不用更高项就得到平方零的余导子。当 $b_2=0$ 时 $\delta=0$，所以 $\mathcal H(3,1)$ 就是 $C_3^1$，在 $W^0,W^1$ 都非零时确有非零的 $\operatorname{Hom}((W^0)^{\otimes3},W^1)$。例 33.2 额外有 $W^2$，允许一次输出在 $W^1$ 之后再被送入 $W^2$；本题不允许这个嵌套，故其延拓结果不同。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** $d_1$ 的核由 $v=(-2,1)^{\mathsf T}$ 生成，像为 $3\mathbb Z$；取 $u=(1,0)^{\mathsf T}$，它是像生成元 $3$ 的提升。$v,u$ 的行列式是 $-1$，确为整数基。此时 $d_2(1)=5v$，而 $d_1(v)=0,d_1(u)=3$，所以两块为 $P_1(5)$ 和 $P_0(3)$。得 $H_1=\mathbb Z/5,H_0=\mathbb Z/3$，其余次数为零。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 无环时，标准形不能有自由单项，也不能有非单位的二项块；故全是单位二项块，逐块用逆微分收缩即可。反例中 $2\mathbb Z$ 是末箭头的核，首箭头单射且末箭头满射，所以在三次均正合。若有收缩，则次数零的同伦条件要求从 $\mathbb Z/2$ 到 $\mathbb Z$ 的提升 $h$ 满足 $q_2h=\mathrm{id}$，但从挠模到无挠的 $\mathbb Z$ 的任何同态均为零。故不可缩。这里的最终链模不自由，不能应用定理。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 所求代表为 $F_0\oplus P_0(6)\oplus P_1(4)$。次数零链模由自由单项与 $P_0(6)$ 的下层组成，秩二；次数一由 $P_0(6)$ 的上层与 $P_1(4)$ 的下层组成，秩二；次数二只有 $P_1(4)$ 的上层，秩一。由推论 34.3 可以同时达到这些最小秩，且再加的单位块只会增加其所在的相邻两次秩。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 第一个块在两次非零的链模秩都是一，第二个都是二，故不存在链复形同构。第二个复形的二阶矩阵 $\operatorname{diag}(3,4)$ 的一阶子式最大公因数为 $1$、二阶行列式为 $12$，所以 Smith 形为 $\operatorname{diag}(1,12)$。这给链同构 $P_0(3)\oplus P_0(4)\cong P_0(1)\oplus P_0(12)$。去掉可缩的单位块后两者同伦等价，且零次同调都为 $\mathbb Z/12$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 总次数 $2,1,0$ 的链模分别为 $\mathbb Z,\mathbb Z^2,\mathbb Z$。次数一先取「第一因子在上层」的向量、再取「第二因子在上层」的向量。依张量微分的符号，$d_2=(-b,a)^{\mathsf T}$、$d_1=(a,b)$，故乘积为零。令 $g=\gcd(a,b)$，Bézout 给 $d_1$ 的像是 $g\mathbb Z$，核由 $(-b/g,a/g)^{\mathsf T}$ 生成，因为 $a/g,b/g$ 互素。$d_2$ 将 $1$ 送入此生成元的 $g$ 倍，且它非零，所以 $H_2=0$、$H_1=\mathbb Z/g$、$H_0=\mathbb Z/g$。$g=1$ 时两个挠群都为零。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 同次块有映射群 $(\mathbb Z/9)[6]$，恰是余类 $0,3,6$ 组成的 $\mathbb Z/3$，生成者为下层系数 $3$、上层系数 $2$（$9\cdot2=6\cdot3$）。它确实把同调类 $1\bmod6$ 送到 $3\bmod9$。邻次块的映射群为 $\mathbb Z/(6,9)=\mathbb Z/3$，生成者在源上层到目标下层的唯一重叠位置取系数 $1$。后者因源和目标同调在不同次数，所有同调映射均零。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** $f$ 满足 $3\cdot2=6\cdot1$。复合 $gf$ 在源上层的系数是 $1\cdot2=2$，即 $[P_0(6),F_1]_{\mathrm h}\cong\mathbb Z/6$ 中的非零类；它仍在同调上为零。第二对映射中，第一箭头将次数一的源上层送入中间块的下层（次数一），第二箭头只在中间块的上层（次数二）非零，故复合在链级已是零。两条各自的同伦类是相邻次数的 $\mathbb Z/2$ 生成者，并不各自为零。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** $F_2\to F_2$ 给 $\mathbb Z$，$P_1(4)\to P_1(6)$ 给 $(\mathbb Z/6)[4]\cong\mathbb Z/2$，$P_1(4)\to F_2$ 给 $\mathbb Z/4$，而 $F_2\to P_1(6)$ 为零，因为目标上层没有闭链。所以总群为 $\mathbb Z\oplus\mathbb Z/2\oplus\mathbb Z/4$。前两份分别是次数二自由同调和次数一挠同调上的映射；最后一份从挠块跨到相邻自由单项，同调完全检测不到。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 将一个上链写成 $(u,v)\in G^2$，上边界仍为 $(aG,0)$，故 $H^1(C;G)=(G/aG)\oplus G$。$T^*$ 把 $(\bar u,v)$ 送到 $(\bar u+\bar v,v)$。若 $G/aG$ 非零，选 $v$ 在其中的像非零，则 $v$ 的任何提升都被剪切移动，故不可能有对它相容的分裂；若 $G/aG=0$，$T^*$ 本身恒等，本例无此障碍。取 $a=4$，$\mathbb Z/6$ 的 $G/4G\cong\mathbb Z/2$，故有障碍；有理数域作为群满足 $4\mathbb Q=\mathbb Q$，所以没有。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 定理 35.2 给 $g^2=0$ 于同伦范畴，因此 $(1+g)(1-g)=1-g^2=1$，反过来同样成立。对给定剪切，$g=T-1$ 由 $P_0(2)\to F_1$ 中的类 $1\bmod2$ 给出，故非零而 $2g=0$ 于同伦范畴。于是 $T^2=1$ 于同伦范畴且 $T\ne1$，阶为二。实际链映射上 $g^2$ 已为零，但 $T^m$ 送 $x$ 到 $x+my$，在整数自由链模中对任何正整数 $m$ 都不等于 $x$，故实际链自同构阶为无穷。

</div>

## 第三十六章

### 有限过滤的基本扰动引理

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** $i$ 将小复形的基 $w$ 送到同名元素；$p$ 保留 $w$，杀掉 $u,v$。取 $h(v)=u/2$、$h(u)=h(w)=0$。则 $dh+hd$ 在 $v$ 上是 $d(u/2)=v$，在 $u$ 上是 $h(2v)=u$，在 $w$ 上是零，恰为 $1-ip$。$pi$ 为一，$h$ 的像在 $p$ 的核里，且 $h$ 杀掉 $i$ 的像和自己的像，故三项边条件都成立。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** $h$ 不升过滤而 $\delta$ 每次至少下降一级，故两个复合每施一次都将 $F_j$ 送入 $F_{j-1}$。从 $F_N$ 施 $N+1$ 次落入 $F_{-1}=0$，于是
$$
        A=\sum_{j=0}^N(-1)^j(\delta h)^j\delta
         =\sum_{j=0}^N(-1)^j\delta(h\delta)^j .
$$
当 $j=N$ 时该项也为零，可再省去，但所写的和已是合法截断。每个非零项至少有一次 $\delta$，所以 $A$ 本身严格降过滤。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 原精简对的 $h(v_1)=u_1$，所以 $I(u_0)=u_0-2u_1$；仅有一次直接项 $11v_0$ 和一次补偿项 $-2\cdot3 v_0$，小微分为 $5v_0$。原矩阵若以 $(v_1,v_0)$ 为行基，两个列是 $(2,11)$、$(1,3)$；将第一列减去两倍第二列得到 $(0,5)$。这正是原复形在同一个代表下的像，给出独立核对。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 展开 $HI=(h-hAh)(i-hAi)$，四项依次是 $hi$、$-h^2Ai$、$-hAhi$、$hAh^2Ai$。第一与第三项用 $hi=0$，其余两项用 $h^2=0$，故全为零。再展开 $(h-hAh)^2$，每项含相邻的 $h^2$，同样全为零。这里没有用 $ph=0$；要验证 $PH=0$ 时才换用那一条。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 令 $C$ 在次数 $2,1,0$ 各有一个基向量 $w_2,w_1,w_0$，分别放在过滤 $2,1,0$。设 $\delta w_2=w_1,\delta w_1=w_0,\delta w_0=0$，这确实严格降过滤，却有 $\delta^2w_2=w_0\ne0$。因为没有要消去的块，$A=\delta,D_K=\delta$，所以候选法不能凭过滤下降就造出微分。不能删除的临界条件是 $(d+\delta)^2=0$。

</div>

## 第三十七章

### 折线路径与推迟的谱序列微分

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 由 $c_1=-2$，修正代表为 $u_0-2u_1$，其像是 $-6v_2$。$E^1$ 只在过滤二的总次数一和过滤零的总次数零各有一份 $\mathbb Z$，故 $d_1=0$；$d_2$ 是乘 $-6$。缩减复形为 $\mathbb Z\xrightarrow{-6}\mathbb Z$，因此 $H_1=0$、$H_0=\mathbb Z/6$，与页上核和余核一致。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** $c_1=-a$、$c_2=(-1)^2a\cdot0=0$，故 $I(u_0)=u_0-a u_1$。第三个系数 $c$ 改变 $D u_2$，但这条从 $u_0$ 出发的折线在第二步被截断，所以 $D_K=0$。次数一留下 $[u_0-a u_1]$，次数零留下 $[v_3]$，分别生成一份 $R$；这是链同伦缩减的内容，不要求 $a,c$ 可逆。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** $h\delta u=a+2b$，再用 $\delta$ 得 $2v+2v=4v$，小微分是 $-4v$。同样，$D(u-a-2b)=(A+2B)-(A+2v)-2(B+v)=-4v$。在正特征域里它为零恰当特征为二；在特征零或其它正特征时，两条路相加没有消失。尽管某一条路的符号可能单独重要，这个例子中二者方向同号。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 系数依次为 $1,-3,-6,6$，代表是 $u_0-3u_1-6u_2+6u_3$，其像为 $30v_4$。$d_1,d_2,d_3$ 均无可能目标；在 $\mathbb Q$ 上 $d_4$ 乘 $30$ 是同构，消去两类。在特征五的域里最后一步给零，$d_4=0$，更高页也无可能微分，两类保留。这里需要逐段保留负号，因为第二个系数本身为负，和两次折返的符号共同给 $c_2=-6$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 取 $K=C,i=p=1,h=0$，式 (36.5) 只剩 $p\delta i=\delta$，即一次扰动。但是 $u$ 的过滤指标为二、$v$ 的指标为零，故这个映射下降两层。$E^1$ 的下一层没有目标，$d_1=0$，而 $d_2[u]=[v]$。因此一次扰动并不等于一页跨度；只有全部扰动都恰下一层时，二者才按本章折线的方式对应。

</div>


## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

此时 $u,v$ 都是二次元，闭元为 $uc-av$，次数为四。$d(uc)=abc$，$d(av)=abc$，由于 $|a|=2$，后者没有额外负号。现在 $z$ 是一次元，$d(bz)=-b\,dz$，所以保持 $u$，换 $v'=v-bz$ 正好满足 $dv'=b(c+dz)$。新旧式的差是 $u\,dz+abz$，而 $|u|=2$ 给出 $d(uz)=(du)z+u\,dz=abz+u\,dz$，恰为所求边界。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

两个乘积分别为 $[a][bt]=[abt]$ 和 $[b][at]=-[abt]$。$abt$ 是唯一的三次外积基元，$d$ 在二次空间为零，所以这两个类都不为零。对三重乘积，$ba=-ab$、$ab=dt$，可选 $u=-t$、$v=t$。由于第一输入为一次，公式为 $(-t)b+bt=2bt$。不定项由一次类的两个乘积组成，均为零；$bt$ 不是二次边界（后者由 $ab$ 张成），且域是 $\mathbb Q$，故陪集恰为 $\{2[bt]\}$，不含零。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

一次闭类由 $[a],[b],[e]$ 张成，唯一的二次边界方向仍是 $ab$。所需两原像可继续取 $u=t$、$v=-t$，给出 $-2[at]$。两侧的歧义分别是 $H^1[a]$ 和 $[a]H^1$；$a^2=0$、$ab$ 是边界，只有 $[ae]$ 或其负号留下。因此
$$
\langle[a],[b],[a]\rangle=-2[at]+\mathbb Q\cdot[ae].
$$
$at,ae$ 都闭合，且任何非平凡线性组合都不在 $dA^1=\mathbb Q\cdot ab$ 内，故两类线性独立。这个陪集仍不含零。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

在源中没有二次空间，故陪集为 $\{0\}$。在靶中仍可取 $u=v=0$ 得到零，但也可取 $u=0,\ v=e$：两个待求原像的乘积都是零，且 $de=0$，于是 (38.1) 为 $ae$。靶中二次空间由 $ae$ 张成且没有边界，不定项 $H^1[a]+[a]H^1$ 恰好覆盖这一维空间。逐点取像只有零，严格小于靶的陪集 $\mathbb Q\cdot[ae]$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

取 $u=xb$，利用 $db=0$ 得 $du=(dx)b=ab$。此时 $uc-(-1)^pav=xbc-(-1)^p(dx)v=(-1)^{p+1}d(xv)$，所以至少一种选择给零类。任意改动 $u$ 可多出一个闭类右乘 $\gamma$，这不必是零。例如在零微分的 $\Lambda_{\mathbb Q}(a,e)$ 中，取 $(0,[e],[e])$，第三输入 $e$ 与中间输入 $e$ 相乘为零。取 $u=v=0$ 给零；取 $u=a$、$v=0$ 则给非零类 $[ae]$。因此「含零」仅说明一种合法选择，没有消除歧义。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

在有序外积基 $1,a,b,t,ab,at,bt,abt$ 上，唯一非零的微分是 $dt=ab$；例如 $d(at)=-aab=0$，其他含 $t$ 的高次项同样有重复因子。按定义唯一非零的 $h$ 是 $h(ab)=t$，所以 $dh+hd$ 固定 $ab$（由 $dh$）与 $t$（由 $hd$），而消去 $1,a,b,at,bt,abt$。另一方面 $i\pi$ 在代表元六项上是恒等，在 $ab$（边界）与 $t$（非闭补空间）上为零。因此 $1-i\pi$ 的逐基元值恰与 $dh+hd$ 一致，固定的基元正是 $t,ab$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

记 $\alpha=[a]$、$\beta=[b]$。三个输入都是一次，所以相邻乘积在 $H$ 中均为零，且 (39.3) 的第二项取加号。已知 $U(\beta,\alpha)=-t$，而 $U(\alpha,\alpha)=U(\beta,\beta)=0$。因此 $T(\beta,\alpha,\alpha)=(-t)a=at$，$T(\beta,\beta,\alpha)=b(-t)=-bt$，取类分别为 $[at]$ 和 $-[bt]$。两个结果在不同的上同调基方向，不能由「固定输入再统一补一个符号」得到。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

仍记 $\alpha=[a]$、$\beta=[b]$。三个中间项的相邻积为 $\alpha^2,\alpha\beta,\beta^2$，全是零。$m_3(\alpha,\beta,\beta)=[tb]=-[bt]$，故左侧项是 $-\alpha(-[bt])=[abt]$；右侧项是 $m_3(\alpha,\alpha,\beta)\beta=[at]\beta=-[abt]$。这两个非零类抵消，其余三项各自为零。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

记 $\alpha=[a]$、$\eta=[at]$、$\beta=[b]$。因为 $db=0$，只在 $(\alpha,\alpha)$ 上加 $b$ 不改变 (39.2) 的微分等式，而 $S(\alpha,\alpha)=\beta$。在三元组 $(\alpha,\alpha,\eta)$ 上，相邻上同调积 $\alpha^2$、$\alpha\eta$ 都为零，且 $U'(\alpha,\eta)=U(\alpha,\eta)=0$，因为 $a\cdot at=0$。式 (39.3) 的改变量就是 $b(at)=-abt$。独立用 (39.7) 算，只有末项 $S(\alpha,\alpha)\eta=\beta\eta=-[abt]$ 可留下，故差确等于 $-(bS)(\alpha,\alpha,\eta)$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

输入 $\beta,\alpha,\beta$ 的所有相邻积为零，所以 $(bS)(\beta,\alpha,\beta)$ 的中间两项为零。$S(\alpha,\beta),S(\beta,\alpha)$ 是一次类，因为两次输入之和减去一次仍是一次；外侧两项于是都是两个一次类的乘积，也为零。这个计算对每个 $S$ 都成立，与其他输入的值无关。而 $m_3(\beta,\alpha,\beta)=2[bt]\ne0$，所以不可能等于这种边界在该输入的取值。

</div>

## 第四十章　局部环的最小自由分解

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

第二行减去 $y$ 倍第一行，再使第二列减去 $x$ 倍第一列，矩阵变为 $\operatorname{diag}(1,x^2)$。两个操作可逆，故分成单位块和乘 $x^2$ 的块。因 $k[[x,y]]$ 是整环，$x^2$ 的乘法无核；再接余核增广就得到自由分解。余核为 $R/(x^2)$，余下二项的微分落在 $\mathfrak m=(x,y)$，故 $\beta_0=\beta_1=1$，其余为零。原两个秩二项不能直接读成两个 Betti 数二。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

在 $\mathbb Z/16$ 中，乘 $2$ 的核是 $(8)$，乘 $8$ 的核是 $(2)$，二者分别是另一条乘法的像。增广的核为 $(2)$。所以 $d_n$ 在奇数次是乘 $2$，偶数次是乘 $8$，每次秩一。两种系数都在极大理想 $(2)$ 内；约化到 $R/(2)$ 后所有微分均零，故每个 $\operatorname{Tor}_n^R(M,R/(2))$ 都是一维 $\mathbb F_2$-空间，包括次数零。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

对第一直和项只用次数零的 $R$。对后两个 $k$ 各用正文的乘 $x$ 分解，直和后 $F_0=R^3$、$F_n=R^2$ 对每个 $n\ge1$，而 $d_1(a,b)=(0,xa,xb)$；高次的 $d_n$ 为 $x$ 倍恒等。每个分块各自正合，条目又全在 $(x)$，故 $\beta_0=3,\ \beta_n=2$（$n\ge1$）。第一关系模是 $0\oplus (x)\oplus(x)$。乘 $x$ 把 $k$ 同构到 $(x)$（乘法不依赖代表，因为 $x^2=0$），故它同构于 $k^2$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

若 $ua+vb=0$，模掉 $u$ 后有 $v\bar b=0$ 于整环 $k[[v]]$，故 $b=uw$。代回并消去非零因子 $u$，得 $a=-vw$。因此 $w\mapsto(-vw,uw)$ 的像恰是核，而且该箭头单射。接上行矩阵和增广，得到长度二的最小自由分解，因为 $u,v$ 都在极大理想内。其 $\beta_2=1$，任一长度一的自由分解都将给出 $\operatorname{Tor}_2^R(k,k)=0$，故不存在这种较短分解。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

设两次分别乘 $a_1,a_0$。交换方块给 $t^3a_1=a_0t^3$，因 $R$ 是整环，$a_1=a_0$。它提升恒等恰当该公共系数为 $1+t^3b$，$b\in R$ 任意，且总是单位。若第二个公共系数为 $1+t^3c$，取从 $F_0$ 到 $F_1$ 的同伦分量为乘 $b-c$。在次数零，$dh$ 为乘 $t^3(b-c)$；在次数一，$hd$ 为同一个乘法，于是等于所需的两个差值。最小对象唯一到同构，并非每个提升用同一个链映射。

</div>

## 第四十一章　完全交的 Tate 分解与 Betti 级数

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

令一次基为 $\xi_x,\xi_y,\xi_z$，取 $\partial\gamma^{[1]}=x^2\xi_x$，这里变量都表示到 $R$ 的像。次数二的基为 $\xi_x\xi_y,\xi_x\xi_z,\xi_y\xi_z,\gamma^{[1]}$；四列分别为
$$
 (-y,x,0)^\mathsf T,\quad(-z,0,x)^\mathsf T,\quad
 (0,-z,y)^\mathsf T,\quad(x^2,0,0)^\mathsf T .
$$
乘行 $D_1=(x,y,z)$ 得前三列零，最后一列为 $x^3=0$。这里 $e=3,c=1$，故级数为 $(1+t)^2/(1-t)$；次数零到五依次为 $1,3,4,4,4,4$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

写 $\gamma_x,\gamma_y$ 分别对应两方程，省略它们的除幂一上标。次数三只有 $\xi_x\gamma_x,\xi_y\gamma_x,\xi_x\gamma_y,\xi_y\gamma_y$。由有符号公式，微分依次为
$$
 x\gamma_x,\qquad y\gamma_x+x\xi_x\xi_y,\qquad
 x\gamma_y-y^2\xi_x\xi_y,\qquad y\gamma_y .
$$
对第一与第四列再取微分，分别为 $x^2\xi_x=0$、$y^3\xi_y=0$。对第二列得到 $xy\xi_x+x(x\xi_y-y\xi_x)=0$；对第三列得到 $xy^2\xi_y-y^2(x\xi_y-y\xi_x)=0$。因而四列满足链条件，且四项整齐地给出 $\beta_3=4$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

此时 $\bar x=0$，但方程 $x=1\cdot x$ 给出 $z_1=\xi_x$。把自由复形看成 $K_R(y)$ 与单变量复形（由 $\xi_x,\gamma$ 生成）的张量积，后者微分为 $\gamma^{[r]}\mapsto \xi_x\gamma^{[r-1]}$、$\xi_x\gamma^{[r-1]}\mapsto0$，即次数零的 $R$ 加上所有 $r\ge1$ 的单位块。与 $K_R(y)$ 张量后，出现两层单位枢轴：一层是每对原符号，另一层是它们乘 $\xi_y$ 后的两个符号，系数 $-1$。在这两个枢轴处的单位消元把对应的四项全消去；等价地，先在单变量复形收缩，再以张量符号延拓收缩。剩下 $R\xrightarrow{y}R\to k$。因此 $\beta_0=\beta_1=1,\ \beta_2=0$，不可按未消元的自由秩计数。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

置 $a=\xi_x\xi_y$，有 $\partial a=x\xi_y-y\xi_x=z'_1-z_1$。在除幂零时取恒等，对 $r\ge1$ 令
$$
 \Phi(u\gamma'^{[r]})=u\bigl(\gamma^{[r]}+a\gamma^{[r-1]}\bigr)
$$
并按 $R$-线性延拓。两次计算都保留 Koszul 前缀 $u$ 的莱布尼茨符号，故只需核对 $u=1$。右侧微分为 $(z_1+\partial a)\gamma^{[r-1]}+az_1\gamma^{[r-2]}$；第一系数为 $z'_1$，且 $az_1=az'_1=0$，因为外代数只来自两个一次生成元。$r=1$ 时最后项不出现。因此 $D\Phi=\Phi D'$。这个映射在各固定次数按除幂次数是恒等加严格降层项，因而可逆；它在次数零是恒等，也与增广相容。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

极大理想 $\mathfrak m=(x,y)$ 满足 $\mathfrak m^2=0$，故第一关系模 $\mathfrak m$ 是两个 $k$ 的直和。对 $k^r$ 的最小满射 $R^r\to k^r$，核为 $\mathfrak m^r\simeq k^{2r}$。归纳得第 $n$ 层要覆盖的模为 $k^{2^n}$，故 $\beta_n=2^n$。若拿 $\beta_1=2,\beta_2=4$ 拟合公式，会得到 $e=2,c=3$；公式次数三的系数应为 $\binom 23+2\cdot3=6$，真实值是 $8$，差二。数出最初两项并不能给出正则列呈示；事实上若满足推论的呈示条件，所有系数都应遵守其公式，第三次即否定了这种呈示。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 令 $U$ 为唯一除幂降算子。选 $a_x=y,a_y=0$，所以 $b_{xy}=1$，其他 $b$ 为零；校正给
$$
 A_x=C_x-E_yU,\qquad A_y=C_y .
$$
由 $C_x^2=E_y^2=C_y^2=0$ 以及 $C_xE_y+E_yC_x=0$，有 $A_x^2=A_y^2=0$。再用 $C_xC_y+C_yC_x=0$ 及 $C_yE_y+E_yC_y=1$，得到 $A_xA_y+A_yA_x=-U$。一次类在目标次数一处的比较提升取 $-A_i$，因此
$$
 \alpha_x\alpha_y+\alpha_y\alpha_x
 =[-\pi(A_xA_y+A_yA_x)]=[\pi U]=\theta.
$$
$\theta$ 在二次除幂生成元上取一，因此非零。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 取 $a_x=x,a_y=y^2$，进一步分解的非零系数是 $b_{xx}=1,b_{yy}=y$，只第一个在剩余域中非零。故三个生成元 $\alpha_x,\alpha_y,\theta$ 的全部关系是
$$
 \theta\alpha_x=\alpha_x\theta,\quad
 \theta\alpha_y=\alpha_y\theta,\quad
 \alpha_x^2=\theta,\quad \alpha_y^2=0,\quad
 \alpha_x\alpha_y+\alpha_y\alpha_x=0.
$$
由定理 42.2，度零只有 $1$，度 $2m$（$m\ge1$）基为 $\theta^m,\alpha_x\alpha_y\theta^{m-1}$；度 $2m+1$（$m\ge0$）基为 $\alpha_x\theta^m,\alpha_y\theta^m$。因此正次数维数一律为二，度三基为 $\alpha_x\theta,\alpha_y\theta$。这也与 Betti 级数 $(1+t)/(1-t)$ 一致。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 可取 $a_x=x+y,a_y=y$，因而 $b_{xx}=b_{xy}=b_{yy}=1,b_{yx}=0$。由平方及混合关系，
$$
 \alpha_x^2=\theta,\quad \alpha_y^2=\theta,\quad
 \alpha_x\alpha_y+\alpha_y\alpha_x=\theta.
$$
所以 $(\alpha_x+\alpha_y)^2=\theta+\theta+\theta=\theta$ 在特征二仍非零。若只在反交换式里令两个指标相等，左侧为 $2\alpha_x^2=0$，右侧也为零，无法决定平方。引理 42.1 的直接平方关系未除以二，故保留了这条信息。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** $x^2$ 是幂级数整环中的非零因子，模掉 $x^2$ 后，以 $1,x$ 为基在 $k[[y]]$ 上自由，乘 $y^3$ 仍是单射，故两者构成正则列。令 $\theta_1,\theta_2$ 分别对应 $x^2,y^3$，则
$$
 \alpha_x^2=\theta_1,\quad \alpha_y^2=0,\quad
 \alpha_x\alpha_y+\alpha_y\alpha_x=0,
$$
且两个二次生成元都中心并相互交换。度四恰有下列五个基元素：
$$
 \theta_1^2,\ \theta_1\theta_2,\ \theta_2^2,\
 \alpha_x\alpha_y\theta_1,\ \alpha_x\alpha_y\theta_2 .
$$
它们由定理 42.2 的有序基给出，确实线性无关；特别 $\alpha_x^4=(\alpha_x^2)^2=\theta_1^2$ 是非零的基元素。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 现有 $a_x=0,a_y=x$，唯一非零 $b$ 为 $b_{yx}=1$。于是
$$
 A_x=C_x,\qquad A_y=C_y-E_xU .
$$
两算子平方仍为零，反交换式仍是 $-U$，其中非零项来自 $C_xE_x+E_xC_x=I$。因此对应一次类平方为零，混合反交换积为 $\theta$。其实两种拆分的外一次基的对偶元相同，二次类由各自除幂塔的第一项给出；定理 42.2 证明每种呈示都无其他关系。这里唯一改变的是 $b_{xy},b_{yx}$ 的分配，而混合系数和 $b_{xy}+b_{yx}$ 始终为一。故两种拆分产生同一个抽象保次数拼接代数，而不必声称其底层链算子逐项相等。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 第一二次型等于 $(x+y)^2$，矩阵秩一；第二形 $x^2+y^2$ 秩二；第三方程的二次部分为零，秩零。它们都是同一个二变量正则局部环中的非零元素，故给超曲面正则列，且 $e=2,c=1$ 相同。依定理 43.2 与代数闭域的二次型分类，三个 Yoneda 代数两两不保次数同构。由命题 43.1，各自 $\dim T_0$ 为 $1,1,0$，仅能分辨第三个与前两个，无法区分前两者。前两者的平方映射具有不同的二次型秩，才实现剩余区分。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 两组第一项均为非零因子 $x^2$；商 $k[[x,y]]/(x^2)$ 是 $k[[y]]$ 上秩二自由模。乘 $y^3$ 或 $y^2$ 都是单射，所以第二项仍非零因子。第一组二次部分是 $x^2,0$，独立数一；第二组是 $x^2,y^2$，独立数二。因此两组 $\dim T_0$ 分别为一、二，定理 43.2 的必要条件不满足。它们的 $e,c$ 同为二，Betti 级数同为 $(1+t)^2/(1-t^2)^2=1/(1-t)^2$，各次维数相同并不保证乘法相同。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** 模掉第一项 $x^2$ 后，第二项成为 $y^3$，根据上题自由模论证仍是非零因子。二次部分为 $x^2,x^2$，所以
$$
 q_{\mathcal E}(a\alpha_x+b\alpha_y)=a^2(\theta_1+\theta_2),\quad
 T_0=k(\theta_1+\theta_2).
$$
取新的二次基 $\tau_1=\theta_1+\theta_2,\ \tau_2=\theta_2$，这个换基在任意域都可逆（矩阵行列式为一）。关系变成 $\alpha_x^2=\tau_1,\alpha_y^2=0,\alpha_x\alpha_y+\alpha_y\alpha_x=0$。这就是题 43.2 第一组的呈示，把 $\tau_j$ 与那组的 $\theta_j$ 对应，保次数同构。实际上两组原方程也生成同一个理想，由第二项减去第一项直接看出；此次计算明确说明了改方程基怎样重新命名二次生成元。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 两形都为秩二，且 $T_0$ 均为一维。对第一形，$q(a\alpha_x+b\alpha_y)=(a^2+b^2)\theta$，当且仅当 $a=b=0$ 时为零。第二形 $q'(a\alpha'_x+b\alpha'_y)=(a^2-b^2)\theta'$，例如 $\alpha'_x+\alpha'_y$ 非零但平方为零。若有 (43.3) 的线性同构，它必须把平方为零的向量集合双射，尤其把非零向量仍送非零；这在两种形式间不可能。因此两个保次数代数不同构。二次生成元乘任何非零实标量均不改变其零集合，所以论证完全不依赖选择的 $\theta$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 在特征二，第一平方映射是 $(a^2+b^2)\theta$，第二平方映射是 $ab\theta'$。两者均有一维非零像张成：第一取 $a=1,b=0$，第二取 $a=b=1$。但第一形极化恒为零，因为 $(a+a')^2=a^2+(a')^2$，第二形极化为 $(ab'+a'b)\theta'$，它在两个坐标基向量上取 $\theta'\ne0$。任何满足 (43.3) 的等价都须把极化等价地送到极化，不可能将零映射送到非零映射。因此两 Yoneda 代数不保次数同构。第一形的平方映射本身非零而极化零，说明仅知极化丢失了纯平方系数。

</div>
