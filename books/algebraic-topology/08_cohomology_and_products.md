# 第八章　上同调、系数与杯积

环面有两条基本环路，两个整数上链可以分别记录沿横向和纵向的绕行。上同调还允许把这两种测量相乘，得到一个在整个环面上取值的二次类。为了看出该类的值，除了知道同调群的秩，还要在一个明确的二维链上计算。把方形沿对角线切成两个三角形后，这个乘法将分别读取每个三角形上的前一条边与后一条边。

## 8.1 上链与泛系数

给定系数阿贝尔群 $A$，令

$$
C^n(X;A)=\operatorname{Hom}_{\mathbb Z}(C_n(X),A),\qquad
(\delta\phi)(c)=\phi(\partial c).
$$

因为 $\partial^2=0$，有 $\delta^2=0$。定义 $H^n(X;A)=\ker\delta^n/\operatorname{im}\delta^{n-1}$。上闭链在边界上取值为零，因此在闭链上的限制产生 $H_n(X)\to A$ 的同态；改换代表只加上在闭链上为零的上边界。这给出**求值映射** $\rho:H^n(X;A)\to\operatorname{Hom}(H_n(X),A)$。连续映射 $f:X\to Y$ 通过前复合 $f_\#$ 在上链与上同调上给出反向映射 $f^*$。棱柱等式与上链配对后给出上链同伦，所以同伦的映射诱导相同的上同调映射。

以下用到自由 $\mathbb Z$-模（或主理想整环上的自由模）的子模仍自由。其证法是良序排列自由基，按初始段过滤自由模及其给定子模。每个后继阶段的子模商嵌入秩一自由模，因此是主理想，为零或秩一自由；为后一情形选取一个生成元的提升，便将该子模的过滤分裂一层。在极限阶段取并，得到所选提升的直和。

**定理 8.1（上同调的泛系数短正合列）**　对任意整数系数自由链复形 $C$ 和任意阿贝尔群 $A$，有

$$
0\longrightarrow \operatorname{Ext}^1_{\mathbb Z}(H_{n-1}(C),A)
\longrightarrow H^n(\operatorname{Hom}(C,A))
\xrightarrow{\rho}\operatorname{Hom}(H_n(C),A)
\longrightarrow0.
$$

**证明**　记 $Z_j=\ker\partial_j$、$B_j=\operatorname{im}\partial_{j+1}$。$B_{n-1}$ 自由，故 $0\to Z_n\to C_n\to B_{n-1}\to0$ 可分裂。任意 $H_n(C)\to A$ 产生一个 $Z_n\to A$，把它沿该分裂延拓到 $C_n$；延拓在 $B_n$ 上为零，故是上闭链。这证明 $\rho$ 满。

在 $\rho$ 的核中，上闭链在 $Z_n$ 上为零，因此唯一写为 $\lambda\partial_n$，其中 $\lambda:B_{n-1}\to A$。这种上闭链为上边界，当且仅当 $\lambda$ 可延拓到 $C_{n-1}$。由于 $C_{n-1}\twoheadrightarrow B_{n-2}$ 可分裂，延拓到 $C_{n-1}$ 和延拓到 $Z_{n-1}$ 的条件等价。故核为

$$
\operatorname{coker}\big(\operatorname{Hom}(Z_{n-1},A)\to\operatorname{Hom}(B_{n-1},A)\big).
$$

这就是用自由分解 $0\to B_{n-1}\to Z_{n-1}\to H_{n-1}(C)\to0$ 计算的 $\operatorname{Ext}^1$。为检查选择，设 $P_1\hookrightarrow P_0\twoheadrightarrow H$ 和 $Q_1\hookrightarrow Q_0\twoheadrightarrow H$ 是两份自由分解。先由 $P_0$ 自由把它到 $H$ 的映射提升到 $Q_0$，再限制到核得到 $P_1\to Q_1$。若换一份提升，两者在 $P_0$ 上的差取值于 $Q_1$，记作 $s:P_0\to Q_1$。对 $\lambda:Q_1\to A$，两个拉回在 $P_1$ 上的差是 $\lambda s$ 从 $P_0$ 的限制，在余核中为零。交换 $P,Q$ 构造反向比较，两向复合和恒等都提升 $H$ 的恒等映射，故在余核上互逆。由 $\lambda\mapsto[\lambda\partial_n]$ 得到所需的核嵌入。

若 $f:C\to C'$ 是链映射，它在闭链和边界上的限制组成上述自由分解之间的态射。对 $\lambda:B_{n-1}(C')\to A$，有 $\lambda\,\partial'_n f_n=\lambda\, f_{n-1}\partial_n$，因此核的识别与前复合交换。求值箭头由限制给出，也与前复合交换；系数的同态则在所有公式中后复合。这证明短正合列的自然性。选取 $C_n\to Z_n$ 的分裂投影可将求值箭头分裂，所得截面依赖这项选择。

例如对 $C$ 的某一段，若 $H_{n-1}(C)=\mathbb Z/m$（$m\ge 1$），则自由分解中的单射可取 $\mathbb Z\xrightarrow{m}\mathbb Z$。上面余核即 $A/mA$。所以有时上同调含有无法由对同次同调求值得到的部分。

## 8.2 杯积与链对角线

设系数为交换环 $R$，记同一个单纯形限制到有序顶点 $v_i,\ldots,v_j$ 的面为 $\sigma[i,\ldots,j]$。对 $p$ 次上链 $\phi$ 和 $q$ 次上链 $\psi$，定义其**杯积**

$$
(\phi\smile\psi)(\sigma)=
\phi(\sigma[0,\ldots,p])\psi(\sigma[p,\ldots,p+q]).
$$

用 $R$ 系数链，张量复形使用微分 $d(a\otimes b)=da\otimes b+(-1)^{|a|}a\otimes db$。上式中的切开方式来自链对角线

$$
D(\sigma)=\sum_{j=0}^n\sigma[0,\ldots,j]\otimes\sigma[j,\ldots,n].
$$

**命题 8.2**　$D$ 是自然链映射。杯积满足 Leibniz 等式

$$
\delta(\phi\smile\psi)=\delta\phi\smile\psi+(-1)^p\phi\smile\delta\psi,
$$

因而下降为上同调上的双线性乘积。它结合，并且连续映射诱导的 $f^*$ 保持乘积。

**证明**　比较 $dD(\sigma)$ 和 $D(\partial\sigma)$。若删去的顶点位于切开点的严格左侧或严格右侧，对应 $D(\partial\sigma)$ 中相同的删点与切开。左侧的符号是删点位置的符号；右侧位置在后一段中减去了前段长度，张量微分的额外符号恰好补回这个长度。剩下的是删掉切开点本身的项。第 $j$ 个切开中从前一段删去 $j$ 得到 $[0,\ldots,j-1]\otimes[j,\ldots,n]$，符号为 $(-1)^j$；它与第 $j-1$ 个切开中从后一段删去其首顶点 $j-1$ 的同一项抵消，后者符号为 $(-1)^{j-1}$。零维面取边界零，故两端没有额外项。这证明链映射等式。

对 $dD=D\partial$ 用 $\phi,\psi$ 逐段求值，得到 Leibniz 等式。若两者闭，则乘积闭；若其中之一改加上边界，变化由该等式也是上边界。两次杯积对应把顶点依次切成三个片段，交界顶点在相邻两片共用，两种加括号给出同一乘积。连续映射与限制到面交换，给出自然性。常值为 $1$ 的零次上闭链代表乘法单位。

## 8.3 张量链的比较与分次交换性

接下来比较积空间的链与张量链。这个比较也为杯积的交换性提供可用的链同伦。所需的局部工具是凸集的锥收缩：设 $C$ 是凸集上的奇异链复形，一定点 $b$ 给出投影 $J$，零次将链送为系数和乘 $b$，其余次数送零。第六章锥公式给出一个升次同态 $h$，满足 $dh+hd=1-J$。若 $C'$ 为另一个凸集的链复形，取相应 $h',J'$，则

$$
K(a\otimes b')=h(a)\otimes b'+(-1)^{|a|}J(a)\otimes h'(b')
$$

满足 $dK+Kd=1-J\otimes J'$。展开两项微分，异侧作用的两项符号相反而消去，剩下 $(1-J)\otimes1+J\otimes(1-J')$。所以两个凸集的张量链中，任何正次闭链以及增广为零的零链都可取边界的原像。

**命题 8.3（积链比较）**　对空间 $X,Y$，公式

$$
\mathrm{AW}(\sigma)=
\sum_{j=0}^n(\operatorname{pr}_X\sigma)[0,\ldots,j]
\otimes(\operatorname{pr}_Y\sigma)[j,\ldots,n]
$$

给出 $C_*(X\times Y;R)$ 到 $C_*(X;R)\otimes_R C_*(Y;R)$ 的自然链同伦等价。对同一个空间的对角线切开 $D$，它与经分次换位 $\tau(a\otimes b)=(-1)^{|a||b|}b\otimes a$ 后的 $\tau D$ 链同伦。

**证明**　$\mathrm{AW}$ 先用命题 8.2 的切开公式，再分别取投影，故为链映射。构造反向链映射 $E$ 时，对一对 $p,q$ 次单纯形 $(\sigma,\eta)$，只需在模型 $\Delta^p\times\Delta^q$ 选一个 $p+q$ 链，然后沿 $\sigma\times\eta$ 映入 $X\times Y$。在 $p=q=0$ 时选唯一顶点。已在较低总次数构造后，对 $\iota_p\otimes\iota_q$，需填边界为 $E(d(\iota_p\otimes\iota_q))$ 的链。它是闭链，因为低次 $E$ 已与微分交换。若其次数为零，两个端点的增广抵消。用模型凸集的锥收缩填入它，并通过后复合给出每个 $(\sigma,\eta)$ 的公式，便得自然链映射 $E$。

下面的递推同时验证三个所需同伦。两张待比较的链映射记作 $u,v$。在次数零，所比各对在顶点上严格相等，取同伦为零。归纳已构造低次同伦 $S$，在每个模型生成元 $e$ 上令 $z=(u-v)e-S(de)$。由低次等式和 $d^2=0$，$dz=0$。若 $z$ 位于正次，用目标模型的收缩给出 $S(e)$ 使 $dS(e)=z$。目标为单一凸集的链时用 $h$，为两凸集的张量链时用 $K$。其余生成元由后复合得到，故该等式在所有生成元上相容延拓。

具体地，比较 $E\mathrm{AW}$ 与恒等时，任意到 $X\times Y$ 的 $n$ 单纯形由其两个投影合成，可取 $\Delta^n\to\Delta^n\times\Delta^n$ 的对角线为模型生成元，目标是凸集 $\Delta^n\times\Delta^n$ 的链。比较 $\mathrm{AW}E$ 与恒等时，模型为 $\iota_p\otimes\iota_q$，目标是两个凸单纯形的张量链。最后比较 $D$ 与 $\tau D$，模型为 $\iota_n$，目标是 $C(\Delta^n;R)\otimes C(\Delta^n;R)$。三种情形的选取都从模型后复合，归纳式因而在每次调用边界时仍适用。

可以把双次数 $(1,0)$ 与 $(0,1)$ 的 $E$ 直接选成水平或竖直的单位边。对两条边的张量 $\iota_1\otimes\iota_1$，取单位正方形的两个定向三角形

$$
[00,10,11]-[00,01,11].
$$

其边界为 $[10,11]-[00,01]-[01,11]+[00,10]$。前两项是 $(v_1-v_0)\otimes\iota_1$ 的像，后两项是 $-\iota_1\otimes(v_1-v_0)$ 的像。因而这个计算是递推中一个具体可选的填法，给出了张量微分中的负号在积空间里的几何来源。

用两个上闭链对 $D\simeq\tau D$ 求值，差值只由同伦式中的 $S\partial$ 项贡献一个上边界。换位对 $p$ 次和 $q$ 次的两项给出 $(-1)^{pq}$，所以在上同调中 $u\smile v=(-1)^{pq}v\smile u$。

## 8.4 主理想整环上的 Künneth 公式

**定理 8.4**　若 $R$ 是主理想整环，则对空间 $X,Y$ 有短正合列

$$
0\longrightarrow\bigoplus_{p+q=n} H_p(X;R)\otimes_R H_q(Y;R)
\longrightarrow H_n(X\times Y;R)
\longrightarrow\bigoplus_{p+q=n-1}\operatorname{Tor}_1^R(H_p(X;R),H_q(Y;R))
\longrightarrow 0.
$$

**证明**　由命题 8.3 可在 $C=C_*(X;R)$、$C'=C_*(Y;R)$ 的张量复形中计算。对 $C$ 记 $Z_p,B_p$ 为闭链与边界，以 $Z_i$ 和 $W_i=B_{i-1}$ 为逐次对象、取零微分得到两个复形 $Z,W$。$0\to Z\to C\xrightarrow{d}W\to0$ 是逐次可分裂的链复形短正合列，末箭头在第 $i$ 次取 $d_i:C_i\to B_{i-1}$。逐次分裂保证与 $C'$ 做张量后仍短正合。$Z_p$ 与 $B_p$ 自由，所以张量后的两端同调分别按相应分次求和，项为 $Z_p\otimes H_q(C')$ 与 $B_p\otimes H_q(C')$。

在该长正合列中，连接同态从后者送到前者。若 $b\in B_p$，取 $c\in C_{p+1}$ 使 $dc=b$，并用闭链 $z'$ 代表 $H_q(C')$ 中的类。提升 $b\otimes z'$ 为 $c\otimes z'$，其边界就是 $b\otimes z'$（现在 $b$ 看成 $Z_p$ 中的元素）。因此连接同态在每对 $(p,q)$ 上就是包含 $B_p\hookrightarrow Z_p$ 的张量。它的余核是 $H_p(C)\otimes H_q(C')$；它的核是由自由分解 $0\to B_p\to Z_p\to H_p(C)\to0$ 计算的 $\operatorname{Tor}_1^R(H_p(C),H_q(C'))$。取所需总次数便得到短正合列。第一箭头可在链层取两个闭链的张量，再用 $E$ 映往积空间。

## 8.5 环面的整系数上同调环

先在圆上构造一个整数上闭链。给每个点 $z\in S^1$ 选取唯一的 $s(z)\in[0,1)$ 满足 $\exp(2\pi i s(z))=z$。对路径 $\alpha$，取它从 $s(\alpha(0))$ 出发的提升，令 $a(\alpha)$ 为提升终点减去 $s(\alpha(1))$，这是整数。由路径提升唯一性，拼接使这个整数相加；由同伦提升，固定端点的变形保持该整数。沿一个奇异三角形，前两条边的拼接与第三条边端点固定同伦，故 $a$ 的上边界为零。绕圆一次时 $a$ 取值 $1$。

在环面上令 $u,v$ 为两坐标投影拉回的 $[a]$。它们对两条坐标环路的求值矩阵为单位矩阵。由第七章的计算和定理 8.1，$u,v$ 是 $H^1(T^2;\mathbb Z)$ 的一组基。

用顶点序列 $(0,0),(1,0),(1,1)$ 和 $(0,0),(0,1),(1,1)$ 将正方形表示为两个奇异 2 单纯形，随后投到环面，分别记为 $\sigma_+$ 与 $\sigma_-$。链 $z=\sigma_+-\sigma_-$ 闭，因为对角线抵消，而其余边在环面的对边识别下两两抵消。在 $\sigma_+$ 上，$u$ 的前边测量横向绕行，$v$ 的后边测量纵向绕行，二者均取值 $1$；在 $\sigma_-$ 上，$u$ 的前边取值 $0$。因此

$$
\langle u\smile v,[z]\rangle=1,\qquad
\langle u\smile u,[z]\rangle=\langle v\smile v,[z]\rangle=0.
$$

由 $H_2(T^2)=\mathbb Z$、$H_1(T^2)=\mathbb Z^2$ 和定理 8.1，二次求值是同构到 $\operatorname{Hom}(\mathbb Z,\mathbb Z)$。取值 $1$ 同时说明 $[z]$ 和 $u\smile v$ 分别生成二次同调与上同调，且 $u^2=v^2=0$。结合分次交换性，得到

$$
H^*(T^2;\mathbb Z)\cong \bigwedge_{\mathbb Z}(u,v),\qquad |u|=|v|=1.
$$

这样，方形的定向二维链与两种一维测量通过杯积配成了 $1$。在定向流形上，基本类使这种配对可以在所有互补次数中组织起来。

再用 Künneth 公式算一个仅由扭项贡献的次数。对 $Y=\mathbb RP^2$，第七章给出 $H_0(Y)=\mathbb Z$、$H_1(Y)=\mathbb Z/2$，其余同调为零。要算 $H_3(Y\times Y)$，次数和为 $3$ 的张量项全为零。$\operatorname{Tor}_1$ 侧在次数和为 $2$ 只剩 $(p,q)=(1,1)$，所以

$$
H_3(Y\times Y)\cong\operatorname{Tor}_1^{\mathbb Z}(\mathbb Z/2,\mathbb Z/2).
$$

把自由分解 $\mathbb Z\xrightarrow{2}\mathbb Z$ 与 $\mathbb Z/2$ 张量后，微分为零，核为 $\mathbb Z/2$。故三次同调为 $\mathbb Z/2$。这个三次类来自两个一次群的扭项；给 $H_*(Y)$ 直接取有分次的张量，只会在次数至多二得到贡献。

## 8.6 Bockstein 与实射影平面的模二杯积

当一个模二上闭链无法提升为模四上闭链时，提升后的上边界会留下一个更高次的类。在次数一，这个障碍恰可用杯平方计算。

对空间 $X$ 取系数短正合列

$$
0\longrightarrow\mathbb F_2
\xrightarrow{\ \bar 1\mapsto\bar 2\ }\mathbb Z/4
\longrightarrow\mathbb F_2\longrightarrow0.
$$

奇异链逐次自由，因而取 $\operatorname{Hom}_{\mathbb Z}(C_*(X),-)$ 后仍逐次短正合。连接同态 $\beta:H^n(X;\mathbb F_2)\to H^{n+1}(X;\mathbb F_2)$ 称为这个系数列的 **Bockstein 同态**。

对模二上闭链 $a$，先选整数上链提升 $\widetilde a$。$\delta\widetilde a$ 在每个单纯形上是偶数，故 $\delta\widetilde a/2$ 是整数上链并且闭。按连接同态的构造，$\beta([a])$ 就是这个上链约化模二的类。换提升时，$\widetilde a$ 只加了 $2b$，所得模二代表因此只加了一个上边界。特别地，$\beta([a])$ 有整数上闭链提升，故 $\beta^2=0$。把整数提升的杯积当作乘积类的提升，再用命题 8.2 的 Leibniz 公式，除以二并约化，可得 $\beta(uv)=\beta(u)v+u\beta(v)$，其中整数符号在模二时化为正号。

**命题（一次类的平方）**　对 $u\in H^1(X;\mathbb F_2)$，有 $\beta(u)=u\smile u$。

**证明**　取一次上闭链 $a$ 表示 $u$，将它在每条奇异边上的值提升为整数 $0$ 或 $1$。在一个奇异三角形上，把三条边的提升值记为 $a_{01},a_{12},a_{02}$。因为 $a$ 闭，$a_{02}$ 是 $a_{01}+a_{12}$ 模二后的 $0$ 或 $1$，所以

$$
(\delta\widetilde a)(\sigma)
=a_{12}-a_{02}+a_{01}
=2a_{01}a_{12}.
$$

除以二后正是杯积定义中前后两条边的乘积。因此 $\beta$ 的代表与 $a\smile a$ 相同。证毕。

令 $X=\mathbb RP^2$。由第七章，$H_0(X)=\mathbb Z$、$H_1(X)=\mathbb Z/2$、$H_2(X)=0$，更高次数为零。泛系数短正合列给出 $H^1(X;A)\cong\operatorname{Hom}(\mathbb Z/2,A)$，其识别与系数变化相容。取 $A=\mathbb Z/4$ 时，非零同态将生成元送到模四的 $2$，经模二约化后为零。因此

$$
H^1(X;\mathbb Z/4)\longrightarrow H^1(X;\mathbb F_2)
$$

是零映射，长正合列使 $\beta:H^1(X;\mathbb F_2)\to H^2(X;\mathbb F_2)$ 为单射。一次与二次上同调均为 $\mathbb F_2$，其中后二次群来自 $\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/2,\mathbb F_2)$。令 $u$ 为一次非零类，则 $u^2=\beta(u)$ 生成二次，三次以上因泛系数式两端均零而消失。加上连通空间的零次单位，得到

$$
H^*(\mathbb RP^2;\mathbb F_2)\cong\mathbb F_2[u]/(u^3),\qquad |u|=1.
$$

平方是否为零在这里由一次类能否提升到模四系数决定，这条信息可以直接从整系数胞腔链的乘 $2$ 边界读出。 [Hatcher, *Algebraic Topology*, §3.2，实射影空间的上同调环](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=36)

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
