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

### 固定底域的双层预算

这一节的加权式使用第十七章的校准和交换，但采用普通窗的
均方根上界，并保留底域的判别式。给定区间 $I=[a,b]$，
记 $B=\ln(b/a)$、$R=1/a-1/b$。设 $E/\mathbb Q$ 全虚 Galois，
$F\subset E$，$f=[F:\mathbb Q]$、$k=[E:F]$、$e=fk$。
对整行 $\lambda\in\mathcal O_E^2$，以 $T_\lambda$ 表示所有
$\tau\in\operatorname{Gal}(E/F)$ 的行 $\tau(\lambda)$ 构成的矩阵，
假定其秩为二。包 $x_\tau$ 的两叶各在频带 $I/2$ 标记一次，
标签取 $\tau^{-1}$。不同包的当前标签互异，故每槽只有一条标记行，
可直接用定理 17.8。设

$$
 \Xi=I_2+e^{-4B/e}T_\lambda^*T_\lambda,\qquad
 j_\lambda=\tfrac12\operatorname{avg}\ln\det\Xi,\qquad
 S_v=\tfrac12 j_\lambda+\operatorname{avg}\ln\|\alpha_v\Xi^{-1/2}\|_2 .
$$

这里 $*$ 在各嵌入上取 Hermitian 共轭，$\operatorname{avg}$ 平均
所有嵌入，$\alpha_v,\beta_v$ 是 $\mathcal O_F$ 幺模旗。
要求有限处权满足严格边际

$$
 \rho=\tfrac12\sum_v n_vw_v
             -\max_L\sum_{v:F\alpha_v=L}n_vw_v>R/f .
$$

写 $\lambda=r_*(\alpha_v+s\beta_v)$，设 $\nu_v(s)\ge c_v\ge0$，
在 $F$ 的局部系数帧中 $s=[s^\flat]+\xi_F b_s$ 模 $\xi_F^2$，
且 $\nu_v(\theta b_s)\ge d_v\le c_v$。这两项界须对诱导本处的每个
嵌入成立。记 $\delta_v=\nu_v(r_*)=\min_j\nu_v(\lambda_j)$，
$\delta_v^{\rm rel}$ 为 $E_v/F$ 的局部相对不同赋值。令

$$
\begin{aligned}
 \Psi_v&=\int_I\min(2w_v,2c_v/u,w_v+d_v/u)\,\frac{du}{u}-B w_v ,\\
 \psi(t)&=\frac{t(1-\gamma+\ln(t/(t-1)))+\ln(t-1)}{2(t-1)},\\
 \Theta&=\psi(b/a)-\tfrac12\ln(2\pi\exp(1)).
\end{aligned}
$$

**引理（覆盖所用的谱不等式）。** 在上述条件下，如果 $w_v,c_v,d_v$
有有限支集，则

$$
 \sum_v n_v\bigl(\Psi_v+2R\delta_v-f w_v S_v\bigr)
 \le R\left(j_\lambda+2B/f+4B/e+2D_F+4\Theta\right),
 \qquad D_F=[F:\mathbb Q]^{-1}\ln|\operatorname{disc}F|.
$$

**证明。** 先算前缀以上的两层重叠。取 $U_\pm=U_0\pm w_v/2$，
$U>U_+$，差行 $x_\tau-\tau(\lambda)y$ 在 $U$ 读，
$\alpha_v y,\beta_v y$ 分别在 $U_\pm$ 读。前缀 $\bmod\,P_L$
读到 $H\gg1+\nu_v(P_L)$。限制到前缀核，即以 $P_L$ 乘缩小的
商上的输入。两层标量规则至多损失
$(\nu_v(P_L)+\nu_v(\pi_{E_v}))/\inf I$ 的温度，故 $H$ 足够大时
原标记支配新商上的深度 $U$ 的双层读数。
选固定 $l$ 使 $l\ln p>2\nu_v(\pi_{E_v})+U\sup I$，
则在原商上加 $\bmod P_Lp^l$ 到 $U$ 也可支配它。于是同
§17.7 的前缀做法，只需算在新商中 $U$ 深的两层读数，与差行旗
同时要求时的重叠。两个约束给同一个探针，且附加位数 $l$
与 $H,P_L$ 无关。

若 $Q_v$ 是 $E_v$ 的剩余域大小，令
$\mathscr L_v=\nu_v(\pi_{E_v})\sum_{j\ge1} R(I\cap Q_v^j I)$。
每个 $\tau^{-1}(x_\tau)$ 的层图容量为 $2BU-4\mathscr L_v$。
这里同周期的两个窗在相同部分共享一个剩余参数；
次数 $2$ 的两个层与另一槽的两个层共有四次接触。
这就是 §17.6 容量式的二阶实例。

已读差行后，未知双层值是 $\lambda\tau^{-1}(y)$。
把旗的两个输入分别用 $k$ 个 $F$ 的局部整基坐标
$Y_{1,i},Y_{2,i}$ 表示，则共同变换矩阵是 $N=r_*D$，
$D_{\tau i}=\tau^{-1}(b_i)$。因为 $D^{\mathsf T}D$ 是相对迹配对，
有 $\nu_v(\det N)=k(\delta_v+\delta_v^{\rm rel}/2)$。
乘一个 Teichmüller 标量 $[z]$，$\nu_v(z)=Z\ge\max(0,-d_v)$，
使变量 $[z](Y_{1,i}+sY_{2,i})$ 在小帧中整定义：
用 $[zs^\flat]+\xi_F[t]$ 代替 $[z]s$，
$\theta[t]=z^\sharp\theta b_s$。平方零核保证这在大帧模
$\xi_{E_v}^2$ 仍成立。目标层图的顶现在是 $g=U+Z/u$。

对齐的 Smith 消元在大帧把目标容量从 $2k\int_Ig\,dB$ 降
$2R\nu_v(\det N)$。再拉回小帧还降 $kR\delta_v^{\rm rel}$。
为验证同小帧较浅读数取并后仍保有这两个减量，
令 $h=g-(\nu_v(\det N)+\nu_v(\pi_{E_v}))/u$。
大帧目标通过伴随矩阵支配所有坐标在 $h$ 的两层。
取 $U$ 够大，小帧较浅读数的顶 $U_++Z/u$ 低于
$h-\delta_v^{\rm rel}/u$。$h$ 上的读数拉到小帧时，第一层至多
在 $h$，再拉 $\xi_F$ 则仅余一层，且因
$\xi_F=w\xi_{E_v}$ 少 $\delta_v^{\rm rel}/u$。加上浅读数仍受
同一个界控制。由 §17.6 的层长度，加回较深部分时拉回及取并
不增加其差额。于是相对不同在目标与浅读数取并之后仍减掉
$R(2\nu_v(\det N)+k\delta_v^{\rm rel})=2kR(\delta_v+\delta_v^{\rm rel})$。

在低旗坐标额外单付一层 $\eta(u)\in[0,w_v]$ 的深度。
第一层可到 $Z/u+\min(U_+,U_-+\eta+c_v/u)$。
第二层可到 $Z/u+\min(U_+,U_-+c_v/u,U_-+\eta+d_v/u)$；
因为 $\xi_F[t]Y_{2,i}$ 的第二层只要 $Y_{2,i}$ 的第一层。
扣掉所付 $\eta$，逐 $u$ 最优值由
$\eta=\min((w_v-c_v/u)_+,(c_v-d_v)/u)$ 达到。相对
$2Z/u+2U_-$ 的净值恰为
$\min(2w_v,2c_v/u,w_v+d_v/u)$：当 $w_v\le c_v/u$，
它为 $w_v+\min(w_v,d_v/u)$；否则是
$\min(2c_v/u,w_v+d_v/u)$。所以旗已供应的净容量为
$k(2RZ+2BU_0+\Psi_v)$。以目标取并上界减去它得到还需要的
费用上界。再从 $k(2BU-4\mathscr L_v)$ 减去这一缺口，得到重叠容量

$$
             k\bigl(2BU_0+\Psi_v+
                    2R(\delta_v+\delta_v^{\rm rel})-4\mathscr L_v\bigr).
$$

各帧精度先选够目标顶、清分母移位与 $H$；辅助浅前缀只需
$l$ 位。以上把条件成本的见证放进相同有限商，故可在任意
极限系统中使用。[相对帧的矩阵损失和双层重叠，强幂数原稿 J 节][emw-source]

全局替换与 §17.10 相同，但大处允许的极点是
$p^{-2}\varphi_v(\lambda)$，其中
$\varphi_v|_F=\sigma|_F$，以便
$\tau^{-1}=\varphi_v^{-1}\sigma$ 是现有包的标签。
这组 Frobenius 的密度为 $k/e=1/f$。固定高带 $[s,\varrho s]$
的共振处，为一条本原行扩大两位，故格的两个对数极小值合计
$-2sR/f+O((\varrho-1)s)+o(s)$。如果第二极小值偏大，最短线在
连续坏带中仍不变，证明同 §17.10，乘整数清离开的小区间。
坏段起点的线高为 $O(s)$，段末 $s'$ 的有限旗范数和由同一线上的
最大权界为 $-\rho s'+O(s)+O((\varrho-1)s')$。
所有极点总宽最多 $2s'R/f+O((\varrho-1)s')$，坏段最短行的无限处
至多 $-s'R/f$。线高非负，所以 $\rho>R/f$ 迫使 $s'/s$ 有界。
由有界间隔、共周期和瓦片恢复的证明可取短行频窗，令无限处
降低两坐标的共同深度 $\Delta=R/f$。在大处用各差行减标记给
$\lambda\tau^{-1}(y)$ 的双层，Frobenius 成为 $\varphi_v(\lambda)\sigma(y)$
的单窗，享有 $2\ln p/u$ 移位，恰付去这个极点。

取每叶未标记宽 $\overline W$，根宽 $2\overline W$。
两坐标投影掉差行后的 Schur 商度量为 $\Xi^{-1}$，
对数体积 $-j_\lambda$。校准给基线两行每升一单位的成本
$2e(2\overline W-\ln P_L)-e j_\lambda-2Bk$。
无限处用普通窗模式，均方根上界和叶频率减半给总校正

$$
 4Rk\left(\overline W+\frac{\bar\ell+B}{e}
                         +\frac{D_E}{2}+\Theta\right)+o(1).
$$

这里 $\bar\ell$ 是各叶的平均旧窗对数长。两处的
$4Rk\overline W$ 精确相消。零尺度差加无限费用，除以 $k$ 后为

$$
 R\bigl(2\ln P_L+j_\lambda+2B/f+4(\bar\ell+B)/e+2D_E+4\Theta\bigr)+o(1).
$$

有限处仍做 §17.10 的三括号比较。第一括号由先验重叠给
$k(4\mathscr L_v+2R\nu_v(P_L))$，两叶各贡献
$\mathscr L_v(I/2)=2\mathscr L_v(I)$。第二括号以上面的容量
交换到备用列，固定扩展位数使短缺 $o(1)$。第三括号中纯、混合
校准相减，两个旗深总和不变，只剩 $2kBU_0+e w_vS_v$。
于是 $4k\mathscr L_v$ 和 $2kBU_0$ 都消去。
在大处旧带由一次 Frobenius 回收 $4R\bar\ell/e$；
有限处求和的前缀项为 $2R\ln P_L$。
相对不同项是 $2R\sum_v n_v\delta_v^{\rm rel}=2R(D_E-D_F)$，
抵消 $2RD_E$ 后只留 $2RD_F$。以 $L$ 取平均再令 $G\to\infty$，
得到所述谱不等式。[短行替换与谱不等式，强幂数原稿 N、D 节][emw-source]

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

**命题 20.2（覆盖上的加权高度）。** 对互素 $N>D>0$，有

$$
 A_b\ln N+A_0\ln(W_*(N)/N)
 < C_2(N,D)+Y_b\ln P(N)+\tfrac{R_b}{2}\ln P(N^2-D^2)
                   +\tfrac{5R_b}{6}\ln D .
$$

| $b$ | $D$ 偶 | $D$ 奇且 $v_2(N)=0$ | $v_2(N)=1$ | $v_2(N)=2$ | $v_2(N)\ge3$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $\sqrt3$ | 12.823642 | 15.625 | 14.22431 | 13.1952 | 13.3491 |
| $b_*$ | 13.436237 | 16.35881 | 14.89752 | 13.8339 | 13.9872 |

**证明。** 先找覆盖点的恰当系数域。$K=F(i)$ 是 $F$ 的二次扩张，
$1,\zeta$ 的相对判别式为 $(\zeta-\zeta^{-1})^2=-1$，
故有限处不分歧。$E=F([L(z)])$ 已是全虚 Galois 域。
确实，对任意共轭 $P_0'$，用单项式矩阵把
$[L(t)]$ 送至 $[(\zeta^j t^{\pm1},1)P_0']$。其共轭作用通过
同时交换 $P_0,P_0'$ 的两行，并把单项式矩阵在前后各交换一次、
再乘单位标量，故这个射影变换在 $F$ 上定义。
$z$ 的共轭均为 $\zeta^j z^{\pm1}$，所以 $E$ 正规。
$z^6$ 的两个根之积为 $-1$，十二个解都在 $K(z)$ 且各自生成它。
故 $[K(z):K]$ 整除 $12$，$k=[E:F]$ 整除 $24$ 且至多 $12$。
每个原坐标的实点在分裂比中模为 $1$，而覆盖点模为 $M^{\pm1}$，
$M=\exp(2h_*)>1$，故 $E$ 全虚且 $k$ 是偶数。
$F$ 的理想类都有范数至多 $\sqrt{12}/2<2$ 的整理想，故可把
各 $[L(t)]$ 取成本原整旗并作幺模补。这样所有 $k$ 个共轭方向
互异，包矩阵 $T_\lambda$ 秩为二。

### 局部权的实际选择

只在 $p^m\parallel N$ 且 $m\ge2$ 时加权，取旗线为最近的
十二次单位根的像。为与小帧比较，令 $V=\nu_v/\ln p$，
$\pi$ 为 $F$ 局部域的均匀参数，$g_0=V(\pi)=1/2$ 若 $p=2,3$，
否则 $g_0=1$。小帧参数 $\xi=\pi-[\pi^\flat]$ 的 Gauss 值为 $g_0$。
若两个整提升 $Z,Z'$ 评价相同，$(Z-Z')/\xi$ 整，且评价值至少
$\min(G(Z),G(Z'))-g_0$，$G$ 是 Gauss 赋值。
这允许先算一个方便的提升，再换为 Teichmüller 提升。
一个元素的不分歧提升属于原帧，保持元素的赋值；
相对它的一阶系数为零。若该元素值为 $c$，则相对括号提升
可保 $c-g_0$。在活动处，所用的归一 $(c_v,d_v)/\ln p$ 为

| 底素数 | $c_v/\ln p$ | $d_v/\ln p$ |
| --- | ---: | ---: |
| $p>3$ | $m$ | $m-1$ |
| $p=3$ | $m-1$ | $m-3/2$ |
| $p=2$ | $m-1$ | $m-1$ |

为证明表，Hensel 在 $\eta=\pm1$ 处给
$V(\eta-\varepsilon)\ge 2m-v_p(2)$，所以
$V(z^6/\varepsilon-1)\ge m$。当 $m-v_p(6)>1/(p-1)$，
取 $p$ 进对数除以 $6$ 再指数，可在不分歧延拓中取得
六次根 $w$，$V(w-1)\ge m-v_p(6)$。例外 $p=2,m=2$ 时
先写 $z^6/\varepsilon=1+4r$，解 $u+u^2=r$。
其剩余多项式可分，$1+2u$ 是所在不分歧域的平方根。
再取其剩余为 $1$ 的三次根，给同一界。故 $t=z/w\in\mu_{12}$。
行列式 $\det(L(z),L(t))=-i(z-t)$ 给相对旗的坐标
$s$ 的值至少 $m-v_p(6)$，并且 $s$ 不分歧。
奇素数用上段提升比较即得一阶界。对 $2$，写
$s=\pi^j u$，$j=2(m-1)$ 为偶数，$u$ 不分歧且整。
令 $s^\flat=(\pi^\flat)^j u^\flat$，展开

$$
 \theta((s-[s^\flat])/\xi)
     =\pi^j\theta((u-[u^\flat])/\xi)+j\pi^{j-1}u .
$$

第一项值至少 $j/2$，第二项因 $j$ 偶也至少 $j/2$。
所以在 $2$ 不损失半阶。换嵌入时用同一个已选 $F$ 旗，
Galois 自同构保持这些局部值、非分歧域和框架，表的界成立。

在非活动处令 $w_v=c_v=0$，取坐标旗使斜率整。
切换 $z,z^{-1}$ 并同换 $P_0$ 两行，将问题化为整元素
$z_0$ 的提升。该斜率是以不分歧整系数作的分式线性函数，
分母为单位。若整提升的一阶系数值 $\ge-\Delta$，称缺陷至多
$\Delta$。用加法、乘法及 $(Z+\xi u)^{-1}=Z^{-1}-\xi Z^{-2}u$
可将此界传到斜率。写 $r_p=v_p(N^2-D^2)$、$\kappa=v_p(D)$，
所用的上界如下。

| 条件 | $\Delta$ |
| --- | ---: |
| $p>3,\ p\nmid D$ | $\tfrac12\mathbf 1_{r_p=1}$ |
| $p=3,\ 3\nmid ND$ | $(3/2-r_3/2)_+$ |
| $3\parallel N$ | $1/2$ |
| $2\nmid ND$ | $1$ |
| $2\parallel N$ | $1/2$ |
| $p>3,\ p\mid D$ | $(1-\kappa/6)_+$ |
| $p=3,\ p\mid D$ | $(3/2-\kappa/6)_+$ |
| $p=2,\ p\mid D$ | $(1-(\kappa-1)/6)_+$ |

逐行验证如下。当 $p\nmid D$，$z$ 为单位。先把
$\eta^2=1-x^2$ 用括号展开，右端和 $\eta$ 的提升平方
Gauss 值均为 $r_p$。先除 $\xi$ 再除 $2\eta$，给平方根一阶
值 $\ge r_p/2-g_0-v_p(2)$。普通素数处当 $r_p=0$ 可直接用
不分歧平方根，$r_p>0$ 时只有 $r_p=1$ 留半阶的缺陷。
从 $y=z^6$ 换到 $z$，对任意整提升 $Y,Z$ 有

$$
 6z^5\theta u_z=\theta u_y+\theta((Y-Z^6)/\xi).
$$

当 $p>3$ 导数是单位，传回该界即可；在奇 $N,D$ 的 $2$，
有 $r_2\ge3$，平方根无缺陷，六次根至多损失一阶。

在表中的另三个小素数情形，$y$ 在底域之上不分歧。
对 $3$，用 $\eta/(\sqrt3)^{r_3}$ 的平方为单位；若 $3\parallel N$，
$y$ 接近某个符号至少一阶。对 $2\parallel N$，写
$\eta=1+2u$、$x=2r$，则 $u^2+u=-r^2$ 为可分的不分歧提升。
令 $\omega$ 为和 $z$ 同剩余的素于 $p$ 的单位根。
此时 $V(y-\omega^6)\ge A$，$3\nmid ND$ 时
$A=\min(3/2,r_3/2)$，另外两种 $A=1$。
$(\omega+T)^6-\omega^6$ 的首个单位系数在 $T^p$，
若 $V(z-\omega)<A/p$，则此项严格最小，与上界矛盾。
在 $Z=\omega+[(z-\omega)^\flat]$ 上同一展开给
$G(y-Z^6)\ge A$，用不分歧提升 $Y=y$ 后由上式得
$V(\theta u_z)\ge A-3/2$，给表中对应三行。

若 $p\mid D$ 且 $\kappa>v_p(2)$，小根
$z_0^6$ 在除以大系数的二次方程中有简单剩余根零，
故不分歧，$V(z_0)=(\kappa-v_p(2))/6=r$。
$G(Y-Z^6)\ge6r$，先除 $\xi$ 再除 $6z_0^5$，
得系数值 $\ge r-g_0-v_p(6)$，给奇素数两行。
对 $2$，以偶数指数 $j=2(\kappa-1)$ 写 $z_0^6=\pi^j u$，
并用 $u^\flat=(z_0^\flat)^6/(\pi^\flat)^j$，
沿活动处的偶指数计算，除 $\xi$ 后的值仍 $\ge6r$，
故最终下界改为 $r-1$。若 $2\parallel D$，系数 $2ix$ 为单位，
对应二次方程有简单剩余根，$z_0$ 为单位，只损失一阶。
这验证最后一行。取 $d_v=-(\ln p)\Delta$。
[旗、高阶导数及例外素数，强幂数原稿 §15.4][emw-source]

### 配权、平均范数和常数

取 $a=3/(8b)$。活动处若 $q=d_v/c_v\in[1/2,1]$，设
$s_*=2/\sqrt3$、$t=w_v/c_v$。扣去旗收费 $w_v\ln2$ 后除以
$c_v$，目标为
$\int_I\min(t,q/u,2/u-t)\,dB-t\ln2$。中间两折点
$q/t,(2-q)/t$ 若在区间内，分段积分给
$t\ln(4q(2-q)/(3t^2))+2t-2/b$。
$t=s_*\sqrt{q(2-q)}$ 使导数为零，此时折点都在 $[1/2,3/2]$
内，故落于两个允许区间中。全式凹，所以找到全局最优；
$1\le t\le s_*$。令 $m'=(1-q)^{-1}$ 并容许 $\infty$，
所得为 $c_v J_{m'}$，$J_z=2s_*\sqrt{1-z^{-2}}-2/b$。
特别是 $J_2=Y_b$。

在使用全局谱式之前只需处理假设加权式失败的 $N,D$。
令 $H=\ln N$，从 $\ln W_*(N)\le 2.801H-1.801\ln P(N)$ 得
$(A_b+1.801A_0)H\ge C_2+(5R/6)\ln D+
 (Y_b+1.801A_0)\ln P(N)$。比较两种 $b$ 的常数得

$$
 H-\ln D\ge27.4,\qquad H\ge6\ln D,\qquad \ln P(N)\le0.42H .
$$

具体 $5R/(6(A_b+1.801A_0))>7$，最后一项的反比例小于 $0.42$；
奇 $D$ 时 $C_2/(A_b+1.801A_0)>27.4$，偶时此比 $>26.66$，
再由 $D\ge2$ 和第一系数给 $H-\ln D>26.66+6\ln 2$。
用行列式乘积公式对同一旗的所有活动处求和，可得其
$\sum n_v c_v\le h_{\rm sp}+\frac12\ln2$，因为各处
$\det(\alpha_v,\lambda)$ 在此旗分组的范数比多降 $c_v$，
无限处仍满足 Hadamard 界。于是
$\rho\ge\frac12(0.58H-\ln6)-s_*(h_{\rm sp}+\ln2/2)>3.9>R/2$。
这里用命题 20.1 给
$2h_{\rm sp}\le (H+\ln2-\ln\gcd(2,D))/6+0.00009$；
余项 $\ln(1+e^{-4h_*})$ 小于
$(1.99e^{27.4})^{-1/3}<0.00009$。全局谱式因此适用。

为把 $j_\lambda,S_v$ 换为分裂高度，以 Minkowski 格舍入一个
标量，使同一整代表在所有嵌入的分裂对数长度趋于 $H_0$，
$H_0\to+\infty$。共轭行经长度归一后给投影平均矩阵
$\mathcal H=(2/k)\sum_\tau P_\tau$，$P_\tau$ 为分裂坐标的
单位行投影。复共轭送分裂比 $t$ 到 $1/\bar t$，所以对角皆为 $1$；
非对角绝对值至多 $\epsilon=2/M$。当 $k=12$，全部比在乘
非平凡六次单位根下不变，非对角为零。
在分裂坐标中 $\Xi$ 除以 $(k/2)\exp(2H_0-4B/e)$ 趋于
$\mathcal H$，其行列式 $\le1$，最小特征值 $\ge1-\epsilon$。
于是 $j_\lambda\le 2H_0-4B/e+\ln(k/2)+o(1)$、
$S_v\le\ln2/2+\epsilon+o(1)$（$\epsilon\le1/2$）。
$\sum n_v\delta_v=H_0-h_{\rm sp}+o(1)$，入谱式后 $H_0,4B/e$
都消去。若 $k<12$，因 $k\mid24$、$k$ 偶，必 $k\le8$。
额外 $2\epsilon\sum_v n_vw_v\le4s_*H\exp(-(H-\ln D)/6)<1.58$
可被 $R\ln(12/k)$ 抵净，使用 $H\le6(H-\ln D)/5$。
所以两种情形均有

$$
 \sum_v n_v(\Psi_v-w_v\ln2)
 \le R\bigl((H+\ln2-\ln\gcd(2,D))/6+
                             0.00009+\ln72+B+4\Theta\bigr).
$$

最后求有限处下界。活动素数 $p>3,3,2$ 的贡献，分别按
$\ln p$ 归一为 $m J_m,(m-1)J_{2(m-1)},(m-1)J_\infty$。
对 $p>3$，$m=2$ 恰为 $2Y_b$；
$m\ge3$ 时 $m(J_\infty-J_m)=2s_*/(m+\sqrt{m^2-1})$ 递减，
故贡献 $\ge3J_3+(m-3)J_\infty$。
直接代值，$3(J_3-Y_b)>3.09 A_0$ 与 $J_\infty-Y_b>1.801 A_0$。
这分别给 $W_*(N)$ 的 $3.09$ 和 $1.801$。
对 $3$ 在 $m\ge3$ 时下界是 $2J_4+(m-3)J_\infty$，
连同 $m=2$，最多短 $R/2$。对 $2$ 的短缺 $\lambda_2(m)$ 可取

$$
 \lambda_2(m)=
  \begin{cases}
   R&m=0,\\
   R/2&m=1,\\
   2Y_b-J_\infty&m=2,\\
   3Y_b+3.09A_0-2J_\infty&m\ge3.
  \end{cases}
$$

前两行来自非活动处的表。其他非活动素数的贡献是
$-R\Delta\ln p$；非分母的奇素数由
$(R/2)\ln P(N^2-D^2)$ 盖住，$3$ 只多一次 $(R/2)\ln3$。
奇分母每个 $\kappa\ge1$ 满足
$(1-\kappa/6)_+\le5\kappa/6$，$3$ 的额外半阶仍计入同一个
$(R/2)\ln3$。所以有限处总下界为
$Y_b(H-\ln P(N))+A_0\ln(W_*/N)-(R/2)\ln P(N^2-D^2)
-(5R/6)\ln D_{\rm odd}-(R/2)\ln3-\lambda_2(m)\ln2$。
相减给左侧的 $A_b=Y_b-R/6$。若 $D$ 奇，右侧常数便是

$$
 R\bigl(\ln72+B+4\Theta+\ln2/6+\ln3/2+0.00009\bigr)+\lambda_2(m)\ln2 .
$$

若 $D$ 偶，$m=0$，常数少收 $\lambda_2(0)\ln2$，
因为从它扣去 $(R/6)\ln2$ 再并入奇分母项，就是
$(5R/6)\ln(2D_{\rm odd})\le(5R/6)\ln D$。
把两个区间的这些常数逐项向上取整，得到表中的严格上界。
例如 $b=b_*,m=1$，用上面 $\Theta$ 的精确值所得常数在
$14.89694$ 与 $14.89695$ 之间。
可用平方夹住根式，再用
$\ln x=2\sum_{j\ge0}((x-1)/(x+1))^{2j+1}/(2j+1)$ 的几何尾界
复核取整（先以二的幂将 $x$ 缩到 $[1,2]$）。
这样排除了原先假设的失败，完成覆盖上的加权高度式。
[加权总和和严格取整，强幂数原稿 §15.5][emw-source]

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
