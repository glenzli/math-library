# 第十二章　球丛的 Gysin 正合列与零截面的自交

欧拉类最初是用来数截面零点的。现在把向量丛里每根纤维的零点删去，只保留单位球面，就能提出一个倒过来的问题：底空间的哪些上同调类在球丛上变成零，哪些新的类来自球面方向？答案不需要先找到整个球丛的胞腔。把球丛放回单位圆盘丛，用相对上同调把纤维方向收进 Thom 类，欧拉类便作为长正合列中一个明确的乘法出现。同一个构造应用到子流形的法丛，还会给出自交数的计算方法。

## 12.1 一条正合列从哪里来

设 $E\to B$ 为秩 $r\ge1$ 的实向量丛，选度量，记 $D(E),S(E)$ 为闭单位圆盘丛及其单位球丛。前三节用普通系数，取 $\mathbb Z$ 时给 $E$ 选定向，取 $\mathbb F_2$ 时定向任意。把欧拉类写作 $e(E)$，模二时它就是上一章的 $w_r(E)$。沿零截面 $D(E)$ 收缩到底空间，相对 Thom 同构为
$$
\Phi:H^{j-r}(B)\xrightarrow{\ \cong\ }H^j(D(E),S(E)),\qquad
\Phi(a)=p^*a\smile U_E.
\tag{12.1}
$$
这里 $p:D(E)\to B$，$U_E$ 为 Thom 类；这是第七章的相对类写法，因为每根圆盘的穿孔部分可径向收缩到单位球面。我们把 Thom 同构作为先修，从它和长正合列推出余下公式。可对照 [Miller 的特征类讲义](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf#page=270)。

**定理 12.1（球丛的 Gysin 正合列）。** 若 $\pi:S(E)\to B$ 是投影，存在自然长正合列
$$
\cdots\to H^{j-r}(B)\xrightarrow{\ \smile e(E)\ } H^j(B)
 \xrightarrow{\ \pi^*\ } H^j(S(E))\xrightarrow{\ \pi_!\ }H^{j-r+1}(B)
 \xrightarrow{\ \smile e(E)\ }H^{j+1}(B)\to\cdots .
\tag{12.2}
$$

**证明。** 取 $(D(E),S(E))$ 的上同调长正合列，用 (12.1) 换掉相对群，用零截面换掉 $D(E)$ 的绝对群。前一个箭头先忘掉相对条件再拉回零截面，故 $p^*a\smile U_E$ 被送为 $a\smile e(E)$，次序与 (12.1) 相同。下一个箭头由限制到 $S(E)$ 给出，在 $H^j(B)$ 的识别下就是 $\pi^*$。最后定义 $\pi_!=\Phi^{-1}\circ\delta$，其中 $\delta$ 是对 $(D(E),S(E))$ 的连接映射，故把次数 $j$ 降为 $j-r+1$。所有替换均为同构，且与相应拉回相容，故正合与自然性一并得到。证毕。

在取值为点的纤维上，(12.1) 的生成元由定向选定，$\pi_!$ 就是该球面的顶次评价（符号由圆盘边界方向给定）。对于 $r\ge2$，球面连通，可将其第 $r-1$ 次生成元与更低的常数类分开：在连通底空间上，存在一个 $H^{r-1}(S(E))$ 类在各球纤维限制为顶次生成元，当且仅当 $e(E)=0$。确切地，在 (12.2) 取 $j=r-1$，自然性说明读出纤维生成元就是 $\pi_!$ 送到 $1\in H^0(B)$；而它有原像恰在后继映射把 $1$ 送为零时。这里得到的是一个上同调类，不是直接造出截面。

## 12.2 从一个 Euler 乘法读出整环

**例题 12.2（Hopf 球丛与复射影空间）。** 取 $\mathbb{CP}^n$ 的复重言线丛 $\gamma$，单位球丛 $S(\gamma)$ 同胚于 $S^{2n+1}$：一个单位向量唯一确定自己的复直线。作为实定向平面丛，$e(\gamma_{\mathbb R})=c_1(\gamma)=-h$，其中 $h=c_1(\gamma^*)$。对于 $2\le j\le2n$，球面的 $H^{j-1},H^j$ 都为零，所以 (12.2) 中
$$
H^{j-2}(\mathbb{CP}^n;\mathbb Z)
 \xrightarrow{\ \smile(-h)\ } H^j(\mathbb{CP}^n;\mathbb Z)
$$
是同构。并且 $H^1(\mathbb{CP}^n)=0$（它由 $\pi^*$ 注入 $H^1(S^{2n+1})$，例如 $n\ge1$ 时后者为零）。从 $H^0=\mathbb Z$ 出发即知偶次类逐阶由 $h^i$ 生成，奇次消失；维数限制使 $h^{n+1}=0$。得到 $H^*(\mathbb{CP}^n;\mathbb Z)=\mathbb Z[h]/(h^{n+1})$（$n=0$ 时也成立，空间只是点）。这里是由相同的一份 Euler 类逐次相乘读出环，而不是只数各阶群的秩。

## 12.3 法丛与自交

设 $i:M\hookrightarrow X$ 是闭嵌入，法丛 $\nu$ 秩为 $r$；整数系数时取定法丛向。取管状邻域，用切除把 $H^*(D(\nu),S(\nu))$ 识别到 $H^*(X,X\setminus M)$（在开管内删掉零截面对应到盘丛向外收缩）；再忘掉相对条件。与 Thom 同构复合得到
$$
i_!:H^k(M)\longrightarrow H^{k+r}(X).
$$
由构造，沿 $M$ 拉回这一类就是沿法丛零截面拉回，故
$$
i^*i_!(a)=a\smile e(\nu).
\tag{12.3}
$$
当 $M,X$ 都闭且定向相容，$i_!(1)$ 是 $M$ 在 $X$ 中的 Poincaré 对偶：在每根小法盘上其相对限制按法向取向等于生成元，故对横截链的评价逐点给出有符号交数。当 $\dim M=r$，自交数因此是 $\langle e(\nu),[M]\rangle$。可从几何再核对一遍：把一份 $M$ 沿横截于零截面的法丛截面略移，交点恰是截面的零点，局部交号就是欧拉指标。向外平移得不到无交副本时，真正的阻碍来自法丛，而不是把原有交点反复计数。

## 12.4 把回返时的负号放进系数

回到[第二章的 Möbius 线丛](02_stiefel_whitney_obstruction.md)。在剪开的底圆上，每个纤维区间都有一份整数相对生成元。粘回去时，端点次序交换，使这个生成元反号。要保留整数读数，可以让系数跟着纤维取向一起反号。这样任取一根纤维作检查时，代表取向的基变一次号，表示这一取向的整数单位也变一次号。

以下设 $B$ 是紧无边界光滑流形，$E\to B$ 是实秩 $r\ge1$ 向量丛，允许不可定向。证明也适用于有有限良覆盖的底空间，其中每个非空有限交都可缩，且 $E$ 在每个覆盖开集上平凡。对紧光滑流形，可以在丛平凡化邻域内取足够小的强凸测地球，再取有限子覆盖。非空交仍沿唯一的最短测地线对交内一个点收缩。

**定义 12.3（丛的取向局部系统）。** 记 $\mathfrak o_E$ 为以整数无限循环群为纤维的局部系统。在点 $b$ 处的群为
$$
(\mathfrak o_E)_b=H_r(D(E_b),S(E_b);\mathbb Z).
$$
在丛的局部标架内，各纤维相对同调用标准圆盘对识别，换标架的同调作用是行列式符号。过渡符号满足复合关系，故这些局部识别拼成局部系统。沿任意路径逐段使用局部标架，得到端点纤维群之间的搬运。沿闭路的回返符号就是[命题 2.8](02_stiefel_whitney_obstruction.md)的取向回返符号，给出 $w_1(E)$ 在该闭路上的评价。选择 $E$ 的连续取向等价于连续选取这些群的生成元，也就是给 $\mathfrak o_E$ 取一个平凡化。

对每个纤维的任一生成元 $u$，令 $u\otimes u$ 对应 $1$，得到自然同构
$$
\mathfrak o_E\otimes\mathfrak o_E\cong\underline{\mathbb Z}.
\tag{12.4}
$$
换成 $-u$ 保持这个配对，沿路径搬运也保持它。类似地 $\mathfrak o_E\otimes\mathbb F_2$ 自然同构于常值的 $\underline{\mathbb F_2}$，因为模二以后两个生成元都对应 $1$。这里的张量是逐纤维张量，沿路同时搬运两个因子。

记带局部系统 $\mathcal L$ 的奇异上同调为 $H^*(X;\mathcal L)$，相对群记为 $H^*(X,A;\mathcal L)$。局部上链在单形首顶点的系数纤维取值，计入不含首顶点的面时沿边把值搬回。作杯积时同样把后一个面的系数搬到原单形的首顶点，再与前一个面的系数张量。这样杯积取值于两个系数系统的张量积。限制、对的长正合列和相对 Mayer–Vietoris 使用带局部系数的版本，见 [Hatcher，*Algebraic Topology*，§3.H](https://pi.math.cornell.edu/~hatcher/AT/ATch3.4.pdf#page=68)。

## 12.5 纤维上的恒等映射怎样拼成 Thom 类

在丛投影 $p:D(E)\to B$ 下，用 $p^*\mathfrak o_E$ 作系数。在每根纤维上，系数系统是常值的 $(\mathfrak o_E)_b$。圆盘对的顶次相对上同调由对顶次相对同调的评价给出同构
$$
H^r(D(E_b),S(E_b);(\mathfrak o_E)_b)
\cong \operatorname{Hom}_{\mathbb Z}\bigl((\mathfrak o_E)_b,(\mathfrak o_E)_b\bigr).
$$
因为圆盘对只有一个顶次相对同调方向，此同构在 $r=1$ 时也一样成立。取恒等映射就指定了一份纤维类。若 $u$ 是某个取向生成元，这份类把 $u$ 送到 $u$，也把 $-u$ 送到 $-u$。

**定理 12.4（带局部系数的 Thom 同构）。** 存在唯一的 $U_E^{\mathrm{tw}}\in H^r(D(E),S(E);p^*\mathfrak o_E)$，在每根纤维上都代表上述恒等映射。对底空间上的任意整数局部系统 $\mathcal A$，乘以这个类给出同构
$$
\Phi_{\mathcal A}:H^j(B;\mathcal A)\longrightarrow
H^{j+r}(D(E),S(E);p^*(\mathcal A\otimes\mathfrak o_E)),
\qquad a\longmapsto p^*a\smile U_E^{\mathrm{tw}}.
\tag{12.5}
$$
这里的整数局部系统指以阿贝尔群为纤维、用群同构作搬运的局部系统。Thom 类及同构对向量丛拉回自然。

**证明。** 先在一个非空可缩的平凡开集 $U$ 上计算。用正交标架把丛对写成 $U\times(D^r,S^{r-1})$，各系数在 $U$ 上是常值的。把 $U$ 收缩到一点可在对的上同调中只保留圆盘对，纤维上的恒等映射唯一给出局部 Thom 类。对系数纤维 $A$，乘这个类在唯一可能非零的次数中，把 $a\in A$ 送到评价为 $a\otimes u$ 的相对类，其中 $u$ 为局部选定的圆盘取向生成元。它是同构，且用 $-u$ 同时改换相对同调与系数中的生成元时，结果仍是同一个类。

现在对有限良覆盖的开集数作归纳，同时证明 Thom 类的存在唯一性和 (12.5)。空交集处所有群为零。将覆盖最后一个开集记为 $V$、前面的并集记为 $U$。$U,V$ 可用归纳假设，$U\cap V$ 也有由各前置开集与 $V$ 相交所得的较短良覆盖。在交叠上，两份局部 Thom 类因逐纤维给出同一个恒等映射而相等。取圆盘丛对在 $U,V$ 上的相对 Mayer–Vietoris。归纳同构 (12.5) 在交叠上给
$$
H^{r-1}\bigl(D(E)|_{U\cap V},S(E)|_{U\cap V};p^*\mathfrak o_E\bigr)
\cong H^{-1}(U\cap V;\mathbb Z)=0.
$$
所以恰有一份相对 $r$ 次类限制为 $U,V$ 的这两份类。它在每一纤维上是恒等映射，也因这个条件而唯一。

对任意 $\mathcal A$，先拉回上链，再在右边乘 Thom 类的一个相对余闭代表，把底空间的 Mayer–Vietoris 列映到圆盘丛对的相应列。微分只作用在左边的上链，乘法与限制交换，所以此映射也与连接同态交换。这适用于定义 Mayer–Vietoris 时使用的从属覆盖小单形上链。由 $U,V,U\cap V$ 上的归纳同构，对包含 $U\cup V$ 项的五项正合段使用五引理，得到整个并集上的同构。最后，拉回丛并使用拉回度量时，纤维相对同调和系数都由同一纤维同构识别，故 $U_E^{\mathrm{tw}}$ 拉回后在每根纤维仍给出恒等映射。唯一性与杯积自然性给出所称的自然性。

若 $E$ 已定向，所选取向使 $\mathfrak o_E$ 变成常系数，$U_E^{\mathrm{tw}}$ 就变成第 12.1 节的普通整数 Thom 类。若 $B$ 连通而 $E$ 不可定向，(12.5) 取 $\mathcal A=\mathfrak o_E$，得到普通整数的 $H^r(D(E),S(E);\mathbb Z)\cong H^0(B;\mathfrak o_E)=0$。此时存在一条翻转纤维取向的闭路，在整数系数里被反号搬运固定的值只有零。

## 12.6 扭曲欧拉类与 Möbius 球丛

**定义 12.5。** 记 $s:B\to D(E)$ 为零截面。将 $U_E^{\mathrm{tw}}$ 忘去相对条件，再沿 $s$ 拉回，定义整数扭曲欧拉类
$$
e_{\mathfrak o}(E)\in H^r(B;\mathfrak o_E).
\tag{12.6}
$$
更换度量时，以纤维上的正径向伸缩在两份单位圆盘丛之间作同胚并识别球面子丛。这保持纤维相对同调及零截面，所以此类只取决于 $E$。

**命题 12.6（模二化与直和）。** 系数模二化 $\mathfrak o_E\to\underline{\mathbb F_2}$ 将 $e_{\mathfrak o}(E)$ 送到 $w_r(E)$。若 $E$ 有处处非零的截面，则 $e_{\mathfrak o}(E)=0$。对同一底空间上的实丛 $E,F$，用按 $E$ 在前、$F$ 在后的纤维取向给出 $\mathfrak o_{E\oplus F}\cong\mathfrak o_E\otimes\mathfrak o_F$，则
$$
e_{\mathfrak o}(E\oplus F)=e_{\mathfrak o}(E)\smile e_{\mathfrak o}(F).
\tag{12.7}
$$

**证明。** 模二后每根纤维的恒等映射给唯一非零的模二相对类，所以 $U_E^{\mathrm{tw}}$ 约化为[第十九章](19_thom_steenrod_squares_and_gysin.md)的模二 Thom 类。约化与忘掉相对条件及拉回都交换，在[第十一章的顶类公式](11_real_projective_bundle_and_stiefel_whitney_classes.md)下，扭曲欧拉类因此约化为 $w_r(E)$。若有处处非零的截面，可缩放为球丛截面。它与零截面在圆盘丛中以纤维线性同伦相连，且投影到底空间始终相同，所以两次拉回使用相同的系数系统。球丛截面拉回绝对像为零，零截面上的结果也为零。

对直和公式，用相对对 $(E,E\setminus0_B)$ 及 $(F,F\setminus0_B)$ 表示两份 Thom 类，这与圆盘丛球丛对的写法相容。将两类拉回到 $E\oplus F$，相对杯积的相对部分是两份零截面补集的逆像之并，恰等于直和的零截面补集。对一根纤维，乘积将按既定顺序取向的直和生成元送到两个原生成元的张量，因此给出规范的恒等映射。由定理 12.4 的唯一性，这就是直和的 Thom 类。忘掉相对条件并沿零截面拉回，得到式 (12.7)。

**推论 12.7（带局部系数的球丛正合列）。** 设 $\mathcal L$ 是 $B$ 上的局部系数系统，$\pi:S(E)\to B$ 为投影。存在正合列
$$
\begin{aligned}
\cdots\longrightarrow H^{j-r}(B;\mathcal L\otimes\mathfrak o_E)
 &\xrightarrow{\ \smile e_{\mathfrak o}(E)\ } H^j(B;\mathcal L)
 \xrightarrow{\ \pi^*\ }H^j(S(E);\pi^*\mathcal L)\\
 &\xrightarrow{\ \pi_!\ } H^{j-r+1}(B;\mathcal L\otimes\mathfrak o_E)
 \xrightarrow{\ \smile e_{\mathfrak o}(E)\ }H^{j+1}(B;\mathcal L)\longrightarrow\cdots .
\end{aligned}
\tag{12.8}
$$

**证明。** 取对 $(D(E),S(E))$ 上系数为 $p^*\mathcal L$ 的长正合列。式 (12.5) 取 $\mathcal A=\mathcal L\otimes\mathfrak o_E$，用式 (12.4) 把两个 $\mathfrak o_E$ 配成常系数。这样相对类先忘掉相对条件再沿零截面拉回，就变成式中右乘 $e_{\mathfrak o}(E)$ 的箭头。绝对圆盘丛群通过零截面回缩识别为 $H^j(B;\mathcal L)$，下一箭头于是为 $\pi^*$。把连接同态的目标经逆 Thom 同构识别得到 $\pi_!$，故正合性沿这些同构传递。

**例题 12.8（Möbius 丛的欧拉类）。** 令 $L$ 为 $S^1$ 上的 Möbius 线丛。沿底圆正向绕一周，$\mathfrak o_L$ 的整数纤维发生变号。用一个零胞腔和一个一胞腔计算，抬到万有覆盖后，定向一胞腔的边界是下一顶点减去起点。它给带 $\mathfrak o_L$ 的胞腔上链微分
$$
C^0(S^1;\mathfrak o_L)=\mathbb Z
\xrightarrow{\ -1-1\ } C^1(S^1;\mathfrak o_L)=\mathbb Z.
$$
所以 $H^0(S^1;\mathfrak o_L)=0$、$H^1(S^1;\mathfrak o_L)=\mathbb Z/2$。将上链模二，度零到度一的微分变为零，度一的约化诱导 $\mathbb Z/2\to\mathbb F_2$ 的同构。$e_{\mathfrak o}(L)$ 的约化是 $w_1(L)$，它由第二章的回返负号给出，为非零类。因此 $e_{\mathfrak o}(L)$ 是扭曲整数群 $\mathbb Z/2$ 的生成元。

也可以只用球丛重算这一生成元。$S(L)$ 是一条圆，经投影双覆盖底圆，因为沿底圆走一圈会换到另一单位向量，走两圈才返回。因此 $\pi^*\mathfrak o_L$ 平凡，$H^1(S(L);\pi^*\mathfrak o_L)=\mathbb Z$。在 (12.8) 取 $\mathcal L=\mathfrak o_L$ 及 $j=r=1$，得到
$$
\mathbb Z\xrightarrow{\ \smile e_{\mathfrak o}(L)\ }\mathbb Z/2
\xrightarrow{\ \pi^*\ }\mathbb Z .
$$
右箭头从有限群到自由群，只能为零。正合性说明左箭头满射，而 $1$ 的像正是 $e_{\mathfrak o}(L)$。在这里保留了整数上的反号，其欧拉障碍落在扭曲系数的群中。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 设 $\gamma$ 为 $\mathbb{RP}^n$ 的重言实线丛，$n\ge2$。认出 $S(\gamma)$，并再用模二 Gysin 列计算其所有上同调群，核对你认出的空间。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 设 $E\to S^2$ 为定向实平面丛，欧拉数是整数 $m$。用整系数算 $S(E)$ 的 $H^0,H^1,H^2,H^3$，分别讨论 $m=0$ 和 $m\ne0$。用 $E=TS^2$ 作检验。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 在例题 12.2 的 Hopf 球丛中，证明 $\pi_!:H^{2n+1}(S^{2n+1};\mathbb Z)\to H^{2n}(\mathbb{CP}^n;\mathbb Z)$ 是同构。与 $\pi^*:H^{2n}(\mathbb{CP}^n;\mathbb Z)\to H^{2n}(S^{2n+1};\mathbb Z)$ 比较（取 $n\ge1$）。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 设 $E=\underline{\mathbb R}\oplus F$ 是定向实秩 $r\ge2$ 丛，底空间连通。证明 $\pi^*:H^j(B;\mathbb Z)\to H^j(S(E);\mathbb Z)$ 在每阶单射；再用一个球丛截面为它给一个加法左逆，并写出由此得到的加法分解。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 设 $\Sigma_g$ 是闭定向亏格 $g$ 曲面。把它作为对角线嵌入 $\Sigma_g\times\Sigma_g$，两因子按这个顺序给积定向。确认对角线的法丛为何是 $T\Sigma_g$ 且定向相容，然后算自交数。

</div>

<div data-mb-exercise="ch12-ex06">

**练习 12.6。** 设 $L$ 是底圆上的 Möbius 线丛，取 $E=L\oplus\underline{\mathbb R}$。写出 $S(E)$ 的圆周粘接模型，用式 (12.8) 求 $H^j(S(E);\mathbb Z)$ 的全部加法群。

</div>

<div data-mb-exercise="ch12-ex07">

**练习 12.7。** 在 $\mathbb{RP}^2$ 上取重言实线丛 $\gamma$。证明 $\gamma\oplus\gamma$ 可定向，并用扭曲欧拉类的约化与乘法公式判定 $e_{\mathfrak o}(\gamma)\smile e_{\mathfrak o}(\gamma)$ 在 $H^2(\mathbb{RP}^2;\mathbb Z)$ 中是否为零。

</div>

<div data-mb-exercise="ch12-ex08">

**练习 12.8。** 对整数 $m$，设 $f_m:S^1\to S^1$ 为 $z\mapsto z^m$，其中 $m=0$ 时为常值映射。求拉回的 Möbius 线丛 $f_m^*L$ 的取向局部系统和扭曲欧拉类，分别处理 $m$ 为奇数或偶数的情形。

</div>

<div data-mb-exercise="ch12-ex09">

**练习 12.9。** 对 Möbius 线丛 $L$，仅用圆盘丛回缩及球丛的覆盖次数，计算 $H^1(D(L),S(L);\mathbb Z)$ 和 $H^2(D(L),S(L);\mathbb Z)$。再改用 $p^*\mathfrak o_L$，计算相对一次群，并说明这个群的生成元怎样约化到模二 Thom 类。

</div>
