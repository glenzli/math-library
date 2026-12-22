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
