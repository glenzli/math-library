# 第四十章　干净相交的超额法丛与交乘积

两条子流形如果横截相交，它们对偶类的杯积就是交集的对偶类。但当交集仍然光滑而实际维数大于预期维数时，直接的交集对偶类具有错误的次数。上一章处理截面的干净零点，用超额丛的 Euler 类修正了这种差别。类似地，对两个子流形的交集，法方向之间会出现一个天然的单射和商丛；这个商丛恰好度量交叠的额外方向。本章在更一般的映射逆像情形证明 Thom 拉回公式，进而计算干净交乘积、线性射影子空间的相交，以及具有光滑不动分支的图像与对角线相交数。所有结果都明确限定在干净相交的拓扑范围内。

## 40.1　干净逆像的法方向

设 $f:M\to X$ 为紧复流形之间的全纯映射，$B\subset X$ 为闭光滑复子流形，复余维 $b$。假设 $Z=f^{-1}(B)$ 为闭光滑复子流形，纯复余维 $c$。有内在法向导数
$$
A:N_{Z/M}\longrightarrow f|_Z^*N_{B/X},\qquad
[v]\longmapsto[df(v)] .
\tag{40.1}
$$
这是良定义的，因为 $f|_Z$ 映到 $B$，其切向导数落在 $TB$ 中。

**定义 40.1（干净逆像）。** 若 (40.1) 单射，称 $Z$ 是 $f$ 对 $B$ 的干净逆像。等价地，所有满足 $df(v)\in TB$ 的切向量 $v$ 恰为 $TZ$。这样的条件允许 $c<b$，由常秩保证商
$$
Q=f|_Z^*N_{B/X}/A(N_{Z/M})
\tag{40.2}
$$
是秩 $b-c$ 的复超额丛。令 $i:Z\hookrightarrow M$、$j:B\hookrightarrow X$ 记两个包含。

**引理 40.2（干净逆像的 Thom 拉回）。** 在 $H^{2b}(M,M\setminus Z;\mathbb Z)$ 中，$f^*U_{B/X}$ 在法丛 Thom 同构下对应 $c_{b-c}(Q)$（纯余维假设如上）。因此绝对上同调中有
$$
f^*(j_!1)=i_!c_{b-c}(Q).
\tag{40.3}
$$

**证明。** 选择 $B$ 在 $X$ 中的管状邻域、以及 $Z$ 在 $M$ 中的管状邻域。紧性允许缩小第二个邻域，使其经 $f$ 映入第一个。用法丛表示，把 $f$ 在其中写为一个基点分量 $f_B(p,v)\in B$ 与一个法向量分量 $w(p,v)\in(N_{B/X})_{f_B(p,v)}$。当 $v=0$ 时，$f_B(p,0)=f(p)$、$w(p,0)=0$。沿路径 $t\mapsto f_B(p,tv)$ 使用复线性平行移动，将 $w(p,v)$ 识别为 $f(p)$ 上法纤维中的向量。该丛同构保持 Thom 类，因为在每根纤维保复定向。于是拉回局部 Thom 类可用这个向量分量表示，且在 $v=0$ 处的法微分为 (40.1)。正如引理 39.2，单射法导数在单位球丛上有正的统一下界；收小半径可将向量分量相对同伦到其线性项而不出现额外零点。此时由法向单射 $A$ 拉回 Thom 类。利用复丛分解 $f|_Z^*N_{B/X}\cong N_{Z/M}\oplus Q$，定理 39.3 证明中的乘积分解给 $U_{Z/M}\smile p^*c_{b-c}(Q)$。切除及忘掉支撑后得到 (40.3)。余维零时直接由零截面拉回也给同式。证毕。

## 40.2　两个子流形的交乘积

令 $M=A_0\subset X$ 为另一个闭光滑复子流形，记包含 $k:A_0\hookrightarrow X$。假设 $Z=A_0\cap B$ 光滑且满足
$$
T_pZ=T_pA_0\cap T_pB
\qquad(p\in Z).
\tag{40.4}
$$
这恰好是包含 $k$ 的干净逆像条件。在点上，超额丛的纤维可简写成
$$
Q_p=T_pX/(T_pA_0+T_pB).
\tag{40.5}
$$
确实，$T_pA_0$ 到 $T_pX/T_pB$ 的像是 $(T_pA_0+T_pB)/T_pB$，故商空间如上。其维数在每个固定维数的交集分支恒定，所以构成向量丛。

记 $i_X:Z\hookrightarrow X$ 为总包含，$[A_0]_X=k_!1,[B]_X=j_!1$ 为两个对偶类。

**定理 40.3（干净交集的超额类）。** 有整数上同调等式
$$
[A_0]_X\smile[B]_X=(i_X)_!c_{\operatorname{rank}Q}(Q).
\tag{40.6}
$$

**证明。** 含复向 Gysin 推出满足投影公式 $k_!(u)\smile v=k_!(u\smile k^*v)$，可从相对 Thom 类的杯积构造得到。故左端为 $k_!(k^*[B]_X)$。用引理 40.2 对包含 $k$ 的干净逆像，$k^*[B]_X=i_!c_{\operatorname{rank}Q}(Q)$，其中 $i:Z\hookrightarrow A_0$。两次 Gysin 的复合是总包含的 Gysin：可由基本类对偶的推前定义直接消去中间对偶，且复定向彼此相容。因此右端为 $(ki)_!c_{\operatorname{rank}Q}(Q)$，即 (40.6)。证毕。

若横截相交，则 $T_pA_0+T_pB=T_pX$，$Q$ 秩零，恢复通常交集公式。若 $A_0=B$，则 $Z=A_0$、$Q=N_{A_0/X}$，所以
$$
[A_0]_X^2=k_!c_{\mathrm{codim}_{\mathbb C}A_0}(N_{A_0/X}),
\tag{40.7}
$$
恰恢复第十二章的自交公式。

## 40.3　相交射影线性空间

设 $X=\mathbb{CP}^n$，$A_0=\mathbb P(U)$、$B=\mathbb P(W)$，其中 $U,W\subset\mathbb C^{n+1}$ 维数分别 $p+1,q+1$，非空交集为 $Z=\mathbb P(U\cap W)$，复维 $d$。记 $H=\mathcal O(1)$。

**命题 40.4（线性空间的超额丛）。** 这些射影线性空间干净相交，且
$$
Q\cong (H|_Z)^{\oplus(n-p-q+d)}.
\tag{40.8}
$$

**证明。** 在 $Z$ 的点对应直线 $\ell\subset U\cap W$，$T_\ell X$ 自然为 $\operatorname{Hom}(\ell,\mathbb C^{n+1}/\ell)$，而两个线性空间的切空间分别是 $\operatorname{Hom}(\ell,U/\ell)$、$\operatorname{Hom}(\ell,W/\ell)$。两空间的交集为 $\operatorname{Hom}(\ell,(U\cap W)/\ell)$，恰为 $T_\ell Z$，故相交干净。商 (40.5) 等于 $\operatorname{Hom}(\ell,\mathbb C^{n+1}/(U+W))$。后一个商为固定向量空间，维数为 $n-p-q+d$；前一个直线的对偶正是 $H|_Z$。所以这些识别随点给出 (40.8)。证毕。

因此 (40.6) 给 $h^{n-p}\smile h^{n-q}=(i_X)_!(h|_Z^{n-p-q+d})$。其右端由投影公式和 $[Z]_X=h^{n-d}$ 变成 $h^{2n-p-q}$，与左侧相同。如果 $n-p-q+d>d$，则限制类已超过 $Z$ 的最高可能次数，结果为零。特别地，两个射影平面在 $\mathbb{CP}^4$ 中沿公共直线相交时，$Q$ 是该直线上的 $H$，交乘积积分仍为一，并不是把整条直线计为很多交点。

## 40.4　对角线与带干净固定分支的图像

现在设 $X$ 是紧复流形，$\dim_{\mathbb C}X=n$，$f:X\to X$ 为全纯映射。记 $G_f=\{(p,f(p)):p\in X\}\subset X\times X$，$\Delta=\{(p,p)\}$。交集自然识别到不动点集 $Z=\{p:f(p)=p\}$。若 $Z$ 光滑，且每个固定点 $p$ 上
$$
\ker(df_p-I)=T_pZ,
\tag{40.9}
$$
则交集干净：图像切向量 $(v,df_pv)$ 属于对角线，当且仅当 $df_pv=v$。由映射 $(u,v)\mapsto v-u$ 对角线切空间的商识别为 $T_pX$，图像切向量在该商的像为 $(df_p-I)v$。因而
$$
Q\cong TX|_Z/\operatorname{im}(df-I).
\tag{40.10}
$$
若各分支的维数不同，应用定理 40.3 时逐个分支求和，故有光滑干净固定分支下的交数公式
$$
\int_{X\times X}[G_f]\smile[\Delta]
=\sum_{Z_\alpha}\int_{Z_\alpha}c_{\dim_{\mathbb C}Z_\alpha}(Q|_{Z_\alpha}).
\tag{40.11}
$$

若额外假设 $df-I$ 诱导在法丛 $TX|_Z/TZ$ 上的自同态可逆，则 $TX|_Z=TZ\oplus\operatorname{im}(df-I)$：像的秩等于法丛秩，且投影到法丛是满射，故与 $TZ$ 交为零。由 (40.10)，$Q\cong TZ$。此时每个固定分支的贡献为 $\int_{Z_\alpha}c_{\dim Z_\alpha}(TZ_\alpha)=\chi(Z_\alpha)$，最后使用第四章 Euler 类与 Euler 特征的关系。只有干净性而没有这个法向可逆条件时，应保留原超额商丛，不应擅自换成 $TZ$。

例如对 $\mathbb{CP}^n$ 上由可对角化线性变换诱导的射影自同构，其各个不同特征值的特征子空间 $U_\alpha$ 给出所有不动分支 $\mathbb P(U_\alpha)$。在该分支上，以对应特征值 $\lambda_\alpha$ 为基准，其他特征子空间的法切方向上导数为 $\lambda_\beta/\lambda_\alpha$；这些数均不为一。故每个分支满足法向可逆条件，其贡献为 $\dim_{\mathbb C}U_\alpha$，全部贡献之和为 $n+1$。这是光滑正则固定分支的交数计算，不是对任意奇异不动点的通用计数规则。

## 习题

<div data-mb-exercise="ch40-ex01" data-mb-answer="ch40-ex01-answer">

**习题 40.1。** 在 $\mathbb{CP}^5$ 中取两个三维射影线性子空间，其交集为二维射影平面。计算超额丛和交乘积类。

</div>

<div data-mb-exercise="ch40-ex02" data-mb-answer="ch40-ex02-answer">

**习题 40.2。** 在 $\mathbb{CP}^4$ 中取一条射影直线与一个包含它的射影平面。计算超额丛，并说明交乘积为什么为零。

</div>

<div data-mb-exercise="ch40-ex03" data-mb-answer="ch40-ex03-answer">

**习题 40.3。** 对复流形 $X$ 的恒等映射，计算 (40.11) 的超额丛及交数，并与对角线自交公式核对。

</div>

<div data-mb-exercise="ch40-ex04" data-mb-answer="ch40-ex04-answer">

**习题 40.4。** 在 $\mathbb{CP}^3$ 上取诱导自同构的对角矩阵 $\operatorname{diag}(1,1,2,3)$。列出固定分支、各自超额丛的秩及贡献，求总交数。

</div>

<div data-mb-exercise="ch40-ex05" data-mb-answer="ch40-ex05-answer">

**习题 40.5。** 在一维复坐标中，映射 $f(z)=z+z^2$ 的局部不动集为 $\{0\}$。验证干净条件失败，并用 $f(z)-z$ 的局部零点绕数算出交贡献。说明不动集光滑为何不够。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
