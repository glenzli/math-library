# 第二十章　强幂数的间隔与有限枚举

$8$ 和 $9$ 都是强幂数，即其每个素因子的指数至少为二。
$7$ 和 $10$ 却各有一个只出现一次的素数。要排除三个相邻的强幂数，
最直接的同余条件只会缩小可搜索范围。射影谱高度还给出一条关于一般公差
的不等式，并将公差一和二化成两个有确切上界的格枚举问题。
约定 $1$ 也是强幂数。

## 20.1 将整除变成对十二个方向的接触

把 $n/d$ 约为 $N/D$，其中 $N>D>0$ 互素，记 $x=N/D$。
取代数数 $z$ 使

$$
z^6-z^{-6}=2ix,\qquad
z^6=ix+\eta,\qquad \eta^2=1-x^2 .
$$

这是次数十二的射影覆盖。令 $\zeta=e^{\pi i/6}$、
$F=\mathbb Q(\sqrt3)$，并用

$$
P_0=\begin{pmatrix}1&\zeta\\1&\zeta^{-1}\end{pmatrix},
\qquad L(t)=(t,1)P_0
$$

变换坐标。十二次单位根 $t$ 给出十二个相异的方向，全部定义在 $F$ 上，
因为复共轭将 $L(t)$ 变为 $t^{-1}L(t)$。在有限处，$P_0$ 及其逆都是
整矩阵，行列式为 $-i$，故保持最大范数。在无限处，用 $P_0^{-1}$
后的 Euclidean 范数。由乘积公式，这定义 $[L(z)]$ 的**分裂高度**，
与行代表无关。（此处的基础域、度量和旗均是强幂数原稿的广义版本。）

**命题 20.1（覆盖上的高度与普通接触）。** 设
$h_*=\frac1{12}\ln(x+\sqrt{x^2-1})$，则

$$
h_{\rm sp}([L(z)])=h_*+\frac12\ln(1+e^{-4h_*})
              +\frac1{12}\ln\frac{D}{\gcd(D,2)}.
$$

若 $p>3$ 且 $p^m\parallel N$，在 $p$ 上方的每一处，$z$ 恰接近一个
十二次单位根 $t$，有 $\nu_v(z-t)=m\ln p$。

**证明。** 每个无限嵌入下，$z^6$ 的模是 $x+\sqrt{x^2-1}$ 或其倒数，
所以 $\ln|z|=\pm2h_*$。将 $\ln\|(z,1)\|_2$ 写成
$\frac12\ln|z|+h_*+\frac12\ln(1+e^{-4h_*})$。
有限处的对数最大范数同样拆为
$\frac12\ln|z|+\frac12|\ln|z||$。
在 $p$ 上方取 $V(p)=1$。若 $V(z)\ne0$，方程左端的两项赋值不同，
故 $6|V(z)|=(v_p(D)-v_p(2))_+$。若右侧非负赋值则 $V(z)=0$。
由乘积公式各处的 $\frac12\ln|z|$ 抵消，有限项相加即得高度式。

在 $p>3$ 且 $p\mid N$ 时 $z$ 是单位，且
$\prod_{t^{12}=1}(z-t)=2ixz^6$。十二个单位根模该处互异，
右侧具有正赋值，恰一项承受全部赋值。坐标变换的行列式是单位，
所以这个赋值也就是相应原始旗上的局部坐标赋值。证毕。

当 $m\ge2$、$p>3$，这处的第二层至少有 $(m-1)\ln p$ 的接触。
可先在 $y^2-2ixy-1=0$ 上用 Hensel 提升两个简单剩余根，再开六次根。
$z$ 与相近的 $t$ 都可在底局部域的不分歧扩张上取。该扩张的整环
在评价环有整的代数提升。若局部坐标 $s=p^m u$，单位 $u$ 的
$\partial u$ 整，故
$\partial s=mp^{m-1}u+p^m\partial u$ 有所需的赋值。
另一方面，若 $p>3$ 在 $N^2-D^2$ 中只出现一次，
$\eta^2=1-x^2$ 给 $\eta$ 的赋值 $\frac12\ln p$。
这在有限处预算里要付分歧代价，解释了为何加权不等式中邻项出现
的是只出现一次的素因子。

## 20.2 由加权高度推出任意间隔

定义
$P(m)=\prod_{p\parallel m}p$、
$T(m)=\prod_{p^3\mid m}p$、
$E_+(m)=\prod_{p^a\parallel m,\ a\ge4}p^{a-3}$，并置

$$
W_*(m)=m\,T(m)^{3.09}E_+(m)^{1.801}.
$$

空积为 $1$。对参数 $b$ 取 $\sqrt3$ 或 $b_*=1+\sqrt{5/8}$，
令 $R_b=8b/3-1/b$、$Y_b=2-2/b$、$A_b=Y_b-R_b/6$，
$A_0=A_{\sqrt3}>0$。$R_b$ 是区间 $[3/(8b),b]$ 的倒频率长度。

**外部输入（覆盖上的加权高度）。** 对互素 $N>D>0$，强幂数原稿
§15 的 Progressions 定理给

$$
 A_b\ln N+A_0\ln(W_*(N)/N)
 < C_2(N,D)+Y_b\ln P(N)+\tfrac{R_b}{2}\ln P(N^2-D^2)
                   +\tfrac{5R_b}{6}\ln D .
$$

| $b$ | $D$ 偶 | $D$ 奇且 $v_2(N)=0$ | $v_2(N)=1$ | $v_2(N)=2$ | $v_2(N)\ge3$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $\sqrt3$ | 12.823642 | 15.625 | 14.22431 | 13.1952 | 13.3491 |
| $b_*$ | 13.436237 | 16.35881 | 14.89752 | 13.8339 | 13.9872 |

在这个输入中，十二个方向和分裂高度由命题 20.1 决定。原稿在
底域 $F$ 的谱高度不等式中选窗口权，并逐一处理 $2,3$ 上方的代数提升，
再由候选方向的行列式界控制稳定性与无限处常数。$Y_b$ 来自活动处的局部
增益，$R_b/6$ 来自双层读数对次数十二的分裂高度收费。
[加权高度、局部旗和常数，强幂数原稿 §15][emw-source]

**定理 20.2（一般间隙）。** 若 $n>d>0$ 且 $n-d,n,n+d$ 都是强幂数，
令 $\beta=1-3/\sqrt{10}$，则

$$
d>\frac{n^\beta}{52}.
$$

**证明。** 先处理原始比值的三个整数。记 $U=P(N-D)P(N)P(N+D)$。
奇素数至多整除其中一项。若 $N,D$ 均奇，两个邻项恰有一个是模 $4$
的 $2$，另一个是 $0$，所以 $2$ 在 $U$ 中出现一次，在
$P(N^2-D^2)$ 中没有。其他情形两者对 $2$ 的计数一致。
于是 $U$ 平方自由，且
$U=P(N)P(N^2-D^2)$ 乘以 $2^{\mathbf1_{ND\ {\rm odd}}}$。

化到指数形式时，乘 $2/R_b$ 令 $\ln P(N^2-D^2)$ 的系数等于 $1$。
希望 $\ln N$ 的系数尽量大。因
$Y_b/R_b=6(b-1)/(8b^2-3)$，对它求导，分子符号为
$5-8(b-1)^2$，最大点恰为 $b_*$. 该处
$\chi=2A_{b_*}/R_{b_*}=5/3-\sqrt{5/2}$ 且 $\beta=3\chi/5$。

以下用 $b=b_*$。将 $(1-2Y_b/R_b)\ln P(N)$ 加到不等式两边，
得到

$$
N^\chi(W_*(N)/N)^{2A_0/R_b}P(N)^{1-2Y_b/R_b}
<e^{2C_2/R_b}D^{5/3}P(N)P(N^2-D^2).
$$

含奇偶修正后，右侧严格小于 $(2345/2)D^{5/3}U$：
$N,D$ 均奇时使用 $C_2\le16.35881$ 并除以 $2$，
否则 $C_2\le14.89752$。可直接核对
$2\cdot16.35881/R_b<\ln2345$ 和
$2\cdot14.89752/R_b<\ln(2345/2)$。左侧的后两个因子至少为一。
若 $U$ 奇，必有 $D$ 偶或 $4\mid N$。前者和 $v_2(N)=2$ 时
$C_2\le13.8339$。若 $8\mid N$，把
$A_0\ln(W_*(N)/N)\ge3.09A_0\ln2$ 移到右侧扣除，
剩下的常数 $13.9872-3.09A_0\ln2<13.8339$。
因为 $2\cdot13.8339/R_b<\ln708$，此时
$N^\chi<708D^{5/3}U$。

现令 $g=\gcd(n,d)$、$N=n/g$、$D=d/g$。每个只一次整除某个约后项
的素数必须整除 $g$，否则原项也只被它除一次。所以
$U\mid\operatorname{rad}(g)$。对每个 $p\mid g$，$N,N-D$ 至少一项
不被 $p$ 整除；相应的原项中 $p$ 的次数等于 $v_p(g)$，故至少为二。
因此 $g$ 是强幂数，$\operatorname{rad}(g)\le g^{1/2}$。
将上面两个 $N^\chi$ 上界取 $3/5$ 次方，得到

$$
d>\frac{n^\beta g^{7/10-\beta}}{C_g},\qquad
C_g=\begin{cases}52,&g\text{ 为奇数},\\70,&g\text{ 为偶数}.\end{cases}
$$

这里分别用 $708^{3/5}<52$、$(2345/2)^{3/5}<70$。
若 $g$ 偶，则 $g\ge4$，而 $4^{7/10-\beta}>70/52$。
两种情形都给出所需结论。证毕。

## 20.3 公差一和二的有限边界

任何强幂数都不等于 $2\bmod4$。若 $d=1$，由此得 $4\mid n$；
若 $d=2$，则 $n$ 必为奇数。两种情形均有 $\gcd(n,d)=1$。
在加权不等式中取 $b=\sqrt3$，并用三项强幂消去两个简单素因子乘积，
可得

$$
\log_2 W_*(n)<
 \begin{cases}
 13.3491/(A_0\ln2)<112.15,&d=1,\\
 (12.823642+(5R_{\sqrt3}/6)\ln2)/(A_0\ln2)<127.35,&d=2.
 \end{cases}
$$

任一强幂数可写成 $n=r^2b^3$，其中 $b$ 平方自由，恰由赋值为奇数的
素数构成。对 $p\mid b$，$p^3\mid n$，故 $nb^3\le W_*(n)$。
定为 $H_1=2^{114}$、$H_2=3\cdot2^{126}$，
便只需在 $nb^3\le H_d$ 内考查两个相邻强幂项 $n,n+d$。

下面解释为什么可以搜索两个二维格。设 $n=bh^2$、$b\mid h$，
在次序 $O=\mathbb Z[\omega]$ 中置 $\omega=\sqrt{-db}$，
$\alpha=d+h\omega$、$I=(d,\omega)$。
有 $I^2=dO$（因为 $\gcd(d,b)=1$）和
$\alpha\bar\alpha=d(n+d)$。令 $M=n+d$，它是与 $2d$ 互素的奇数。
对 $u\mid M$ 取 $K_u=(u,\alpha)$。直接计算得

$$
K_u\bar K_u=uO,\quad K_uK_v=K_{uv}\ (uv\mid M),\quad IK_M=\alpha O .
$$

第一式的积包含 $u^2$ 和 $u(\alpha+\bar\alpha)=2du$，反向包含由
范数式给出。第二式用 $\alpha^2=2d\alpha-dM$ 及
$\gcd(uv,2d)=1$，从乘积中恢复生成元 $\alpha$。最后一式中乘积
包含 $d\alpha,M\alpha$，故包含 $\alpha$；反向用
$dM=\alpha\bar\alpha$ 和 $M\omega=\alpha(\omega+bh)$。

写 $M=D_1^2 E_1^3$，置 $X=K_{D_1}$、$Y=I K_{E_1}$、
$L=XY$、$w=dD_1E_1$，$\gamma=d\alpha$。所得
$L\bar L=wO$、$X^2Y^3=\gamma O$。取 $L$ 中最短的非零 $z$，
令 $J=z\bar L/w$、$a=N(z)/w$，其中 $N$ 为二次范数。
由 $z\bar L\subseteq L\bar L$ 得 $J$ 为整格，且
$LJ=zO$、$J\bar J=aO$。后一等式给 $[O:J]=a$：
$u\bar v$ 的 $\omega$ 系数等于 $u,v$ 在整基中的行列式（差一个符号），
这些系数生成的整数理想恰由格的指数生成。
若 $J$ 的 $\omega$ 系数有公共整数因子，它还整除实部（乘 $\omega$ 再取
系数），因此 $J\subseteq kO$。这会给 $z/k\in L$，与最短性矛盾。
所以 $J$ 有基 $a,x+\omega$。平移或共轭后可取 $0\le 2x\le a$。
记 $c=N(x+\omega)/a$。最短性给 $c\ge a$，且
$a c-x^2=db$、$\gcd(a,2x,c)=1$。最后一个条件由
$J\bar J/a$ 生成的整数部分是 $(a,2x,c)$ 得到。

取 $t=z^3/\gamma$、$s=\bar z^2\gamma/w^2$。
由 $L^3=\gamma X$、$YL^2=\gamma O$ 得
$t\in J^3$、$s\in I\bar J^2$，且 $t^2s^3=d a^6\alpha$。
对两个格分别用归一二次型
$q_J(t)=N(t)/a^3$、$q_I(s)=N(s)/(da^2)$。范数与实部给两式：

$$
q_J(t)^2q_I(s)^3=n+d\le\lfloor H_d/b^3\rfloor+d,\qquad
  \operatorname{Re}(t^2s^3)=\pm d^2a^6 .
$$

允许正负号可各自翻转向量。反向，若在上述整参数格中找到满足两式的
向量，因为 $t^2s^3/(da^6)\in I$，其实部为 $\pm d$，
所以范数恢复 $n=bh'^2$。再留 $n>d$、所需奇偶及 $b^3\mid n$，
便恢复所求强幂数对。对每个 $b\le H_d^{1/6}$，关系
$a c-x^2=db$ 与 $c\ge a,2x\le a$ 也给 $a\le\sqrt{4db/3}$。
这给出枚举的完整有限参数范围。

**外部输入（两个枚举的覆盖）。** 强幂数原稿 §16 的 Finite ranges
命题及配套记录，在以上两个范围中得到 $46$ 和 $15$ 个互异的候选中心。
论文按两个向量中较小的归一范数枚举，并对剩余向量求二次或三次方程
的整解。每个候选都有一枚满足 $p\parallel(n-d)$ 的见证素数。
例如公差一的 $(8,9)$ 用 $7\parallel7$，公差二的 $(25,27)$ 用
$23\parallel23$。记录可用表内的平方立方分解、见证素性和整除验证，
完整覆盖另依赖两个理想格枚举的正确执行。结合上面的截止值，即排除
公差一和二。$8,9$ 的存在又表明连续强幂数的最长长度恰为二。
[有限搜索原稿 §16][emw-source] · [候选表、素性证书与复核入口][emw-check]

## 20.4 完全幂的同类问题

Beal 命题的纸面证明也使用射影高度。不同之处在于它用次数六和十二的
两种覆盖追踪三项和的局部阶；两个立方项的情况还可用
Eisenstein 整数中的因子分解。原稿在两个立方、余项为至少四次幂时，
把和的线性因子看成一个 Eisenstein 整数上的三项和。去掉共同的
三上方因子后，原始的高次整除给高度截断，再排除有限的剩余情形。
[Beal 与三阶素数，纸面路线和计算入口][beal-source]

**外部输入（Beal）。** 若正整数满足 $x^i+y^j=z^k$，
$i,j,k\ge3$，则 $x,y,z$ 有一个共同素因子。对等指数情形，除以
$\gcd(x,y,z)^k$ 得一组总体最大公因数为一的正整数解，与该命题矛盾。
因此 Beal 直接推出 Fermat 大定理。官方 Lean 目标给这两个结论，
其中 Beal 的证明采用另一条论证。
[Beal 与 Fermat 的 Lean 目标说明](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md)

## 习题

<div data-mb-exercise="applications-pairwise-coprime">

**习题 20.1。** 采用 Beal 命题。若 $x^i+y^j=z^k$ 且 $\gcd(x,y)=1$，
对 $i,j,k$ 能说什么？说明等指数情形的约分为什么可用于这一推论。

</div>

<div data-mb-exercise="powerful-two-lattices">

**习题 20.2。** 在 $O=\mathbb Z[\sqrt{-2}]$ 中取 $J=O$。
对 $n=8,d=1$ 取 $t=1+\sqrt{-2}$、$s=1$；
对 $n=25,d=2$ 取 $t=1$、$s=-2+\sqrt{-2}$。
验证两例的归一范数和实部等式，再分别指出缺失邻项的见证素数。

</div>

[emw-source]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf
[emw-check]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/verification/computations/README.md
[beal-source]: https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026
