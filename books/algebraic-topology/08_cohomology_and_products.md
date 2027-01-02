# 第八章　上同调、系数与杯积

上同调由奇异链复形的对偶复形构造；当系数为交换环时，杯积赋予上同调分次环结构。仅由同调群的加法结构通常不能确定上同调环的乘法。本章建立上同调泛系数公式、杯积的链级构造和积空间链复形的比较，并在环面的有向二维闭链上计算一次生成元的杯积。

## 8.1 上链与泛系数

给定系数阿贝尔群 $A$，令

$$
C^n(X;A)=\operatorname{Hom}_{\mathbb Z}(C_n(X),A),\qquad
(\delta\phi)(c)=\phi(\partial c).
$$

因为 $\partial^2=0$，有 $\delta^2=0$。定义 $H^n(X;A)=\ker\delta^n/\operatorname{im}\delta^{n-1}$。上闭链在边界上取值为零，因此在闭链上的限制诱导 $H_n(X)\to A$ 的同态；更换上同调代表仅相差一个在闭链上取值为零的上边界。这给出**求值映射** $\rho:H^n(X;A)\to\operatorname{Hom}(H_n(X),A)$。连续映射 $f:X\to Y$ 以前复合 $f_\#$ 定义上链映射并诱导反变上同调映射 $f^*$。对棱柱等式取对偶即得上链同伦，所以同伦的映射诱导相同的上同调映射。

以下将使用自由 $\mathbb Z$-模（或主理想整环上的自由模）的子模仍自由。证明时对自由基取良序，由初始段定义自由模的过滤及其子模的诱导过滤。每个后继阶段的子模商嵌入秩一自由模，因此是主理想，为零或秩一自由；在秩一情形选取生成元的提升，即得到相应后继过滤层的分裂。在极限序数处取递增并，从而子模为所选提升生成的自由子模的直和。

**定理 8.1（上同调的泛系数短正合列）**　对任意整数系数自由链复形 $C$ 和任意阿贝尔群 $A$，有

$$
0\longrightarrow \operatorname{Ext}^1_{\mathbb Z}(H_{n-1}(C),A)
\longrightarrow H^n(\operatorname{Hom}(C,A))
\xrightarrow{\rho}\operatorname{Hom}(H_n(C),A)
\longrightarrow0.
$$

**证明**　记 $Z_j=\ker\partial_j$、$B_j=\operatorname{im}\partial_{j+1}$。$B_{n-1}$ 自由，故 $0\to Z_n\to C_n\to B_{n-1}\to0$ 可分裂。任意 $H_n(C)\to A$ 诱导 $Z_n\to A$，沿所选分裂将其延拓到 $C_n$；延拓在 $B_n$ 上为零，故是上闭链。这证明 $\rho$ 满。

在 $\rho$ 的核中，上闭链在 $Z_n$ 上为零，故唯一表示为 $\lambda\partial_n$，其中 $\lambda:B_{n-1}\to A$。这种上闭链为上边界，当且仅当 $\lambda$ 可延拓为 $C_{n-1}$ 上的同态。由于 $C_{n-1}\twoheadrightarrow B_{n-2}$ 可分裂，延拓到 $C_{n-1}$ 和延拓到 $Z_{n-1}$ 的条件等价。故核为

$$
\operatorname{coker}\big(\operatorname{Hom}(Z_{n-1},A)\to\operatorname{Hom}(B_{n-1},A)\big).
$$

该余核正是由自由分解 $0\to B_{n-1}\to Z_{n-1}\to H_{n-1}(C)\to0$ 所计算的 $\operatorname{Ext}^1$。为验证与自由分解的选取无关，设 $P_1\hookrightarrow P_0\twoheadrightarrow H$ 和 $Q_1\hookrightarrow Q_0\twoheadrightarrow H$ 是两个自由分解。由 $P_0$ 的自由性，将其到 $H$ 的映射提升至 $Q_0$，限制于核即得 $P_1\to Q_1$。若改取另一提升，两个 $P_0$ 上的同态之差取值于 $Q_1$，记作 $s:P_0\to Q_1$。对 $\lambda:Q_1\to A$，两个拉回在 $P_1$ 上的差是 $\lambda s$ 在 $P_0$ 的该子模上的限制，在余核中为零。交换 $P,Q$ 构造逆向比较映射，两个复合及恒等链映射均提升 $H$ 的恒等映射，故所得余核映射互逆。由 $\lambda\mapsto[\lambda\partial_n]$ 得到所需的核嵌入。

若 $f:C\to C'$ 是链映射，它在闭链群和边界群上的限制给出上述自由分解之间的态射。对 $\lambda:B_{n-1}(C')\to A$，有 $\lambda\,\partial'_n f_n=\lambda\, f_{n-1}\partial_n$，因此对核的识别与前复合自然相容。求值映射由限制给出，也与前复合交换；系数同态对应于上述各处的后复合。这证明短正合列的自然性。选取 $C_n\to Z_n$ 的分裂投影可得到求值映射的一个分裂截面，但该截面依赖于所作选择。

例如对 $C$ 的某一段，若 $H_{n-1}(C)=\mathbb Z/m$（$m\ge 1$），则自由分解中的单射可取 $\mathbb Z\xrightarrow{m}\mathbb Z$。上面余核即 $A/mA$。故上同调可能含有无法由同次同调上的求值确定的 Ext 项。

## 8.2 杯积与链对角线

设系数为交换环 $R$，记同一个单纯形限制到有序顶点 $v_i,\ldots,v_j$ 的面为 $\sigma[i,\ldots,j]$。对 $p$ 次上链 $\phi$ 和 $q$ 次上链 $\psi$，定义其**杯积**

$$
(\phi\smile\psi)(\sigma)=
\phi(\sigma[0,\ldots,p])\psi(\sigma[p,\ldots,p+q]).
$$

在 $R$ 系数链复形的张量积上取微分 $d(a\otimes b)=da\otimes b+(-1)^{|a|}a\otimes db$。上述杯积公式由下列链对角线给出

$$
D(\sigma)=\sum_{j=0}^n\sigma[0,\ldots,j]\otimes\sigma[j,\ldots,n].
$$

**命题 8.2**　$D$ 是自然链映射。杯积满足 Leibniz 等式

$$
\delta(\phi\smile\psi)=\delta\phi\smile\psi+(-1)^p\phi\smile\delta\psi,
$$

因而下降为上同调上的双线性乘积。它结合，并且连续映射诱导的 $f^*$ 保持乘积。

**证明**　比较 $dD(\sigma)$ 和 $D(\partial\sigma)$。若删去的顶点严格位于分界顶点之前或之后，对应 $D(\partial\sigma)$ 中相同的删顶点操作及分界顶点。左侧的符号是删点位置的符号；右侧顶点在后段中的编号减去了前段的维数，而张量微分的符号因子补偿了该变化。余项为删除分界顶点产生的项。分界顶点为 $j$ 时从前段删去 $j$ 得到 $[0,\ldots,j-1]\otimes[j,\ldots,n]$，符号为 $(-1)^j$；它与第 $j-1$ 个分界项中从后段删去其首顶点 $j-1$ 的同一项抵消，后者符号为 $(-1)^{j-1}$。零维单纯形的边界为零，因此两端无额外项。这证明链映射等式。

对等式 $dD=D\partial$ 的两个张量因子分别用 $\phi,\psi$ 求值，得到 Leibniz 等式。上闭链的杯积为上闭链；改变任一上同调代表时，其杯积的差由该等式知为上边界。两次杯积对应将有序顶点分为三个相邻部分，分界顶点由相邻两部分共有，两种结合方式得到相同的乘积。连续映射与限制到面交换，给出自然性。常值为 $1$ 的零次上闭链代表乘法单位。

## 8.3 张量链的比较与分次交换性

以下构造积空间的奇异链复形与张量链复形之间的链同伦等价，并用相同构造证明杯积的分次交换性。先利用凸集奇异链复形的锥算子：设 $C$ 是凸集上的奇异链复形，固定点 $b$ 确定链投影 $J$，零次将链映为系数和乘以 $b$，其余次数的映射为零。第六章锥公式给出一个升次同态 $h$，满足 $dh+hd=1-J$。若 $C'$ 为另一个凸集的链复形，取相应 $h',J'$，则

$$
K(a\otimes b')=h(a)\otimes b'+(-1)^{|a|}J(a)\otimes h'(b')
$$

满足 $dK+Kd=1-J\otimes J'$。展开两项微分，分别作用于不同张量因子的交叉项符号相反而抵消，剩下 $(1-J)\otimes1+J\otimes(1-J')$。所以两个凸集的张量链中，任意正次闭链及增广为零的零链均为边界。

**命题 8.3（积链比较）**　对空间 $X,Y$，公式

$$
\mathrm{AW}(\sigma)=
\sum_{j=0}^n(\operatorname{pr}_X\sigma)[0,\ldots,j]
\otimes(\operatorname{pr}_Y\sigma)[j,\ldots,n]
$$

给出 $C_*(X\times Y;R)$ 到 $C_*(X;R)\otimes_R C_*(Y;R)$ 的自然链同伦等价。对同一空间的链对角线 $D$，它与经分次换位 $\tau(a\otimes b)=(-1)^{|a||b|}b\otimes a$ 后的 $\tau D$ 链同伦。

**证明**　$\mathrm{AW}$ 由命题 8.2 的链对角线与两个投影诱导的链映射复合而得，故为链映射。构造反向链映射 $E$ 时，对一对 $p,q$ 次单纯形 $(\sigma,\eta)$，只须在模型空间 $\Delta^p\times\Delta^q$ 选取一个 $p+q$ 次链，再经 $\sigma\times\eta$ 映入 $X\times Y$。在 $p=q=0$ 时选唯一顶点。已在较低总次数构造后，对 $\iota_p\otimes\iota_q$，须构造边界为 $E(d(\iota_p\otimes\iota_q))$ 的链。该给定边界为闭链，因为低次 $E$ 已与微分交换。若给定边界的次数为零，其两个端点的增广相消。利用凸模型空间的锥算子构造其边界原像，并通过后复合给出每个 $(\sigma,\eta)$ 的公式，便得自然链映射 $E$。

以下用同一递推构造所需的三种链同伦。两个待比较的链映射记作 $u,v$。在次数零，各待比较的链映射在顶点上相等，取同伦为零。假定已构造低次数的链同伦 $S$，在每个模型生成元 $e$ 上令 $z=(u-v)e-S(de)$。由低次等式和 $d^2=0$，$dz=0$。若 $z$ 为正次闭链，由目标模型上的链收缩得到 $S(e)$ 使 $dS(e)=z$。目标为单一凸集的链时用 $h$，为两凸集的张量链时用 $K$。对一般生成元由后复合定义，故链同伦等式在线性延拓后仍成立。

具体地，比较 $E\mathrm{AW}$ 与恒等时，任意到 $X\times Y$ 的 $n$ 单纯形由其两个投影合成，可取 $\Delta^n\to\Delta^n\times\Delta^n$ 的对角线为模型生成元，目标是凸集 $\Delta^n\times\Delta^n$ 的链。比较 $\mathrm{AW}E$ 与恒等时，模型为 $\iota_p\otimes\iota_q$，目标是两个凸单纯形的张量链。最后比较 $D$ 与 $\tau D$，模型为 $\iota_n$，目标是 $C(\Delta^n;R)\otimes C(\Delta^n;R)$。三种构造均通过模型空间上的定义及后复合，在各边界面上与已构造的低次数同伦相容。

在双次数 $(1,0)$ 与 $(0,1)$ 可将 $E$ 直接选为水平或竖直单位边。对两条边的张量 $\iota_1\otimes\iota_1$，取单位正方形的两个定向三角形

$$
[00,10,11]-[00,01,11].
$$

其边界为 $[10,11]-[00,01]-[01,11]+[00,10]$。前两个带符号的边项为 $(v_1-v_0)\otimes\iota_1$ 的像，余下两个带符号的边项为 $-\iota_1\otimes(v_1-v_0)$ 的像。因而这个计算是递推构造的一个具体选择，验证张量微分的符号与积空间的边界定向相容。

将两个上闭链与链同伦等式 $D\simeq\tau D$ 配对，差仅由链同伦等式中的 $S\partial$ 项给出一个上边界。换位对 $p$ 次和 $q$ 次的两项给出 $(-1)^{pq}$，所以在上同调中 $u\smile v=(-1)^{pq}v\smile u$。

## 8.4 主理想整环上的 Künneth 公式

**定理 8.4**　若 $R$ 是主理想整环，则对空间 $X,Y$ 有短正合列

$$
0\longrightarrow\bigoplus_{p+q=n} H_p(X;R)\otimes_R H_q(Y;R)
\longrightarrow H_n(X\times Y;R)
\longrightarrow\bigoplus_{p+q=n-1}\operatorname{Tor}_1^R(H_p(X;R),H_q(Y;R))
\longrightarrow 0.
$$

**证明**　由命题 8.3 可在 $C=C_*(X;R)$、$C'=C_*(Y;R)$ 的张量复形中计算同调。对 $C$ 记 $Z_p,B_p$ 为闭链与边界，以 $Z_i$ 和 $W_i=B_{i-1}$ 分别为各次数的群，并令微分为零，构造两个复形 $Z,W$。$0\to Z\to C\xrightarrow{d}W\to0$ 是逐次可分裂的链复形短正合列，末映射在第 $i$ 次取 $d_i:C_i\to B_{i-1}$。逐次分裂保证与 $C'$ 取张量积后仍为短正合列。$Z_p$ 与 $B_p$ 自由，所以张量后的两端链复形的同调分别为相应总次数的直和，项为 $Z_p\otimes H_q(C')$ 与 $B_p\otimes H_q(C')$。

在该长正合列中，连接同态从后者的同调群映到前者的同调群。若 $b\in B_p$，取 $c\in C_{p+1}$ 使 $dc=b$，并用闭链 $z'$ 代表 $H_q(C')$ 中的类。取 $b\otimes z'$ 的提升为 $c\otimes z'$，其边界就是 $b\otimes z'$（此处将 $b$ 视为 $Z_p$ 中的元素）。因此连接同态在每对 $(p,q)$ 上为包含映射 $B_p\hookrightarrow Z_p$ 与相应同调群的张量积。它的余核是 $H_p(C)\otimes H_q(C')$；它的核是由自由分解 $0\to B_p\to Z_p\to H_p(C)\to0$ 所计算的 $\operatorname{Tor}_1^R(H_p(C),H_q(C'))$。按所需总次数取直和即得短正合列。第一映射由两个闭链的张量积经 $E$ 映到积空间的链映射诱导。

## 8.5 环面的整系数上同调环

先在圆上构造一个整数上闭链。对每个点 $z\in S^1$ 取唯一的 $s(z)\in[0,1)$ 满足 $\exp(2\pi i s(z))=z$。对路径 $\alpha$，取它从 $s(\alpha(0))$ 出发的提升，令 $a(\alpha)$ 为提升终点减去 $s(\alpha(1))$，该差为整数。由路径提升唯一性知其对拼接具有可加性；由同伦提升知对端点固定同伦不变。在一个奇异三角形的边界内，前两条边的拼接与第三条边端点固定同伦，故 $a$ 的上边界为零。沿圆的正向生成环路时 $a$ 取值 $1$。

在环面上令 $u,v$ 为两个坐标投影的上同调拉回 $[a]$。它们对两条坐标环路的求值矩阵为单位矩阵。由第七章的计算和定理 8.1，$u,v$ 是 $H^1(T^2;\mathbb Z)$ 的一组基。

取顶点序列 $(0,0),(1,0),(1,1)$ 和 $(0,0),(0,1),(1,1)$ 将正方形剖分并参数化为两个奇异二维单纯形，再与到环面的商映射复合，分别记为 $\sigma_+$ 与 $\sigma_-$。链 $z=\sigma_+-\sigma_-$ 闭，因对角边的贡献抵消，其余各边经环面的对边识别后也两两抵消。在 $\sigma_+$ 上，$u$ 在前边上的求值为横向绕行数，$v$ 在后边上的求值为纵向绕行数，二者均取值 $1$；在 $\sigma_-$ 上，$u$ 的前边取值 $0$。因此

$$
\langle u\smile v,[z]\rangle=1,\qquad
\langle u\smile u,[z]\rangle=\langle v\smile v,[z]\rangle=0.
$$

由 $H_2(T^2)=\mathbb Z$、$H_1(T^2)=\mathbb Z^2$ 和定理 8.1，二次求值映射为到 $\operatorname{Hom}(\mathbb Z,\mathbb Z)$ 的同构。求值为 $1$ 说明 $[z]$ 和 $u\smile v$ 分别生成二次同调与上同调，且 $u^2=v^2=0$。再由分次交换性可得

$$
H^*(T^2;\mathbb Z)\cong \bigwedge_{\mathbb Z}(u,v),\qquad |u|=|v|=1.
$$

因此环面的两个一阶上同调生成元的杯积在定向二维闭链上取值为 $1$。在定向闭流形上，基本类可用于定义所有互补次数的杯积配对。

下面用 Künneth 公式计算仅由 Tor 项贡献的一个同调群。对 $Y=\mathbb RP^2$，第七章给出 $H_0(Y)=\mathbb Z$、$H_1(Y)=\mathbb Z/2$，其余同调为零。为计算 $H_3(Y\times Y)$，注意次数和为 $3$ 的张量项全为零。$\operatorname{Tor}_1$ 项中次数和为 $2$ 只剩 $(p,q)=(1,1)$，所以

$$
H_3(Y\times Y)\cong\operatorname{Tor}_1^{\mathbb Z}(\mathbb Z/2,\mathbb Z/2).
$$

把自由分解 $\mathbb Z\xrightarrow{2}\mathbb Z$ 与 $\mathbb Z/2$ 张量后，微分为零，核为 $\mathbb Z/2$。故三次同调为 $\mathbb Z/2$。该三次同调群由两个一次同调群的 Tor 项给出；若只取 $H_*(Y)$ 的分次张量积，则总次数至多为二。

## 8.6 Bockstein 与实射影平面的模二杯积

对系数短正合列，连接同态给出模二上同调类提升到模四上同调类的障碍。在一次上同调中，该障碍与杯平方一致。

对空间 $X$ 取系数短正合列

$$
0\longrightarrow\mathbb F_2
\xrightarrow{\ \bar 1\mapsto\bar 2\ }\mathbb Z/4
\longrightarrow\mathbb F_2\longrightarrow0.
$$

奇异链群在每一次数均为自由阿贝尔群，因此应用 $\operatorname{Hom}_{\mathbb Z}(C_*(X),-)$ 后仍得到逐次短正合列。连接同态 $\beta:H^n(X;\mathbb F_2)\to H^{n+1}(X;\mathbb F_2)$ 称为这个系数列的 **Bockstein 同态**。

对模二上闭链 $a$，选取一个整数上链作为提升 $\widetilde a$。$\delta\widetilde a$ 在每个单纯形上是偶数，故 $\delta\widetilde a/2$ 为整数上闭链。按连接同态的构造，$\beta([a])$ 就是这个上链约化模二的类。若选取另一整数提升，则 $\widetilde a$ 相差 $2b$，所得模二代表仅相差一个上边界。特别地，$\beta([a])$ 有整数上闭链提升，故 $\beta^2=0$。以两个整数提升的杯积作为乘积类的提升，再用命题 8.2 的 Leibniz 公式，除以二并约化，可得 $\beta(uv)=\beta(u)v+u\beta(v)$，因为模二化后整数符号均为正号。

**命题（一次类的平方）**　对 $u\in H^1(X;\mathbb F_2)$，有 $\beta(u)=u\smile u$。

**证明**　取一次上闭链 $a$ 表示 $u$，将它在每条奇异边上的值提升为整数 $0$ 或 $1$。在一个奇异三角形上，把三条边的提升值记为 $a_{01},a_{12},a_{02}$。因为 $a$ 闭，$a_{02}$ 是 $a_{01}+a_{12}$ 模二后的 $0$ 或 $1$，所以

$$
(\delta\widetilde a)(\sigma)
=a_{12}-a_{02}+a_{01}
=2a_{01}a_{12}.
$$

除以二所得值正是杯积公式中前边与后边的求值乘积。故 $\beta$ 的链级代表与 $a\smile a$ 相同。证毕。

令 $X=\mathbb RP^2$。由第七章，$H_0(X)=\mathbb Z$、$H_1(X)=\mathbb Z/2$、$H_2(X)=0$，更高次数为零。泛系数短正合列给出 $H^1(X;A)\cong\operatorname{Hom}(\mathbb Z/2,A)$，其识别与系数变化相容。取 $A=\mathbb Z/4$ 时，非零同态将生成元送到模四的 $2$，经模二约化后为零。因此

$$
H^1(X;\mathbb Z/4)\longrightarrow H^1(X;\mathbb F_2)
$$

是零映射，长正合列使 $\beta:H^1(X;\mathbb F_2)\to H^2(X;\mathbb F_2)$ 为单射。一次与二次上同调均为 $\mathbb F_2$，其中二次群由 $\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/2,\mathbb F_2)$ 给出。令 $u$ 为一次非零类，则 $u^2=\beta(u)$ 生成二次，三次以上因泛系数式两端均零而消失。结合连通空间的零次乘法单位，得到

$$
H^*(\mathbb RP^2;\mathbb F_2)\cong\mathbb F_2[u]/(u^3),\qquad |u|=1.
$$

因此此处一次上同调类的杯平方为零当且仅当它可提升至模四上同调。该障碍可由整系数胞腔链复形中乘 $2$ 的边界映射确定。 [Hatcher, *Algebraic Topology*, §3.2，实射影空间的上同调环](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=36)

## 练习

<div data-mb-exercise="cohomology-moore-space">

**练习 8.1**　对练习 7.1 中 $m\ge 2$ 的空间，用泛系数短正合列计算 $H^1(X;\mathbb Z)$、$H^2(X;\mathbb Z)$ 与 $H^1(X;\mathbb Z/m)$。

</div>

<div data-mb-exercise="cohomology-torus-kunneth">

**练习 8.2**　使用 Künneth 公式重新计算 $T^2=S^1\times S^1$ 的三个非零整数系数同调群。指出哪个张量项产生二维同调。

</div>

<div data-mb-exercise="cohomology-bockstein-attachment-parity">

**练习 8.3**　令 $X_m$ 为将一个二维胞腔沿度数 $m$ 的映射附着到圆所得的空间，其中 $m\ge2$ 为偶数。设 $u$ 为 $H^1(X_m;\mathbb F_2)$ 的非零类。确定哪些 $m$ 使 $u^2$ 非零。

</div>

[查看第八章解答](SOLUTIONS.md#第八章)
