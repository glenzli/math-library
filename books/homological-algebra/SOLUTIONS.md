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
