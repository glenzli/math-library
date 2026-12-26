# 第二百二十四章　群测度空间函数对角的基本构造与半有限矩阵迹

此前已经研究有限指标包含的 Jones 基本构造，但概率保测群测度空间的函数对角包含在群无限时具有无穷指标。对于这种包含，仍可直接在规范迹平方空间上加入到函数代数平方空间的正交投影，得到一个更大的 von Neumann 代数。正规协变表示使这个较大代数具有极其具体的形式：它恰是群坐标上的全部有界算子与函数代数的 von Neumann 张量积。它带有自然的忠实正规半有限迹，并在由 Jones 投影构成的有限迹算子上满足原规范迹公式。这将为下一章构造相对可和性所需的中心态奠定基础。

## 224.1　规范迹表示上的 Jones 投影

设 $G$ 为可数离散群，概率保测作用于标准概率空间 $(X,\mu)$。令
$$
A=L^\infty(X,\mu),\qquad M=A\rtimes_\gamma G,\qquad
\tau(x)=\int_X E_A(x)\,d\mu .
$$
无须假设作用自由；当本质自由时，$A$ 还是第 208 章的 Cartan MASA。正规协变表示为
$$
\pi(f)(\delta_h\otimes\eta)
=\delta_h\otimes\pi_0(\gamma_{h^{-1}}(f))\eta,\qquad
u_g(\delta_h\otimes\eta)=\delta_{gh}\otimes\eta ,
$$
其中 $\pi_0$ 为函数乘法表示。$\Omega=\delta_e\otimes1_X$ 实现 $\tau$，并且如定理 213.3 的平方稠密性论证所示，$M\Omega$ 稠密于 $\ell^2(G)\otimes L^2(X,\mu)$。故该正规表示就是规范迹的 GNS 表示，下面将 $\pi(f)$ 与 $f\in A$ 识别。

Jones 投影 $e_A$ 指 $L^2(M,\tau)$ 到 $L^2(A,\tau)$ 的正交投影。在上述坐标下，$A\Omega$ 给单位群坐标上的全部有界函数向量，闭包为 $\delta_e\otimes L^2(X,\mu)$，因此
$$
e_A=|\delta_e\rangle\langle\delta_e|\otimes I.
$$

**命题 224.1（Jones 压缩关系）。** 对任意 $x\in M$，
$$
e_A x e_A=E_A(x)e_A .
\tag{224.1}
$$

**证明。** 在迹平方表示中，保迹条件期望 $E_A$ 是到 $L^2(A)$ 的正交投影（定理 58.2）。对任意 $a\in A$，$e_A(a\Omega)=a\Omega$，并有
$$
e_A x e_A(a\Omega)=E_A(xa)\Omega
=E_A(x)a\Omega=E_A(x)e_A(a\Omega)
$$
（中间使用条件期望的右 $A$ 模性质）。在 $L^2(A)$ 的稠密子空间上相同，而两边对其正交补均为零，且均为有界算子，所以得到 (224.1)。也可以从相应的单位群坐标公式直接检验。证毕。

定义基本构造为
$$
\langle M,e_A\rangle=\{M,e_A\}''\subseteq B(L^2(M,\tau)).
$$
它一般不是有限迹代数。

## 224.2　基本构造的全部群坐标矩阵

记 $E_{ij}$（$i,j\in G$）为 $\ell^2(G)$ 上的标准矩阵单位，$E_{ij}\delta_h=\mathbf1_{\{j\}}(h)\delta_i$。将函数乘法表示 $\pi_0(A)$ 识别为 $A$，我们证明基本构造完全等于群矩阵代数。

**定理 224.2（基本构造的具体实现）。** 在上述表示下，
$$
\langle M,e_A\rangle=B(\ell^2(G))\bar\otimes A .
\tag{224.2}
$$
特别地，对于任意 $i,j\in G$、$f\in A$，
$$
u_i f e_A u_j^*=E_{ij}\otimes\pi_0(f).
\tag{224.3}
$$

**证明。** 式 (224.3) 可逐群坐标计算：先用 $u_j^*$ 将第 $j$ 个坐标移到单位群坐标，$e_A$ 保留它并湮灭其他坐标，此时 $f$ 的作用为 $\pi_0(f)$；最后用 $u_i$ 移到第 $i$ 个坐标，恰为右边。故基本构造包含全部这种带函数矩阵单位。

另一方面，$u_g=\lambda_g\otimes I$ 属于右边的张量积，$e_A$ 也是。$f$ 的正规协变表示为逐坐标乘以 $\gamma_{h^{-1}}(f)$。在群有限坐标投影的递增网下，此有界对角矩阵是有限对角函数矩阵的强极限，也属于右边。于是 $M$ 和 $e_A$ 均在右边，故基本构造包含于右边。

为证反向，右边张量积空间中任意算子 $T$ 的矩阵项属于 $\pi_0(A)$：对单个 $B(\ell^2(G))$ 算子与 $A$ 函数的张量显然，矩阵项读取超弱连续，$A$ 弱闭，故推广至张量积。对任意有限 $F\subseteq G$，记 $P_F=\sum_{i\in F}E_{ii}\otimes I$，有限压缩
$$
P_F T P_F=\sum_{i,j\in F} E_{ij}\otimes\pi_0(T_{ij})
$$
属于基本构造，由 (224.3) 而知。有限 $F$ 递增穷尽 $G$ 时，$P_F\to I$ 强收敛，且 $\|T\|$ 有限，所以 $P_F T P_F\to T$ 强收敛。基本构造强闭，故也包含 $T$。证毕。

尤其矩阵单位把基本构造里的任意有限角变成 $M_F(A)$，与第 213 章的群有限坐标压缩相对应；但现在这些有限角位于一个固定的 von Neumann 代数内。

## 224.3　自然的半有限矩阵迹

在基本构造 $\mathcal B=\langle M,e_A\rangle$ 的正锥上，定义扩展值泛函
$$
\operatorname{Tr}_{\mathcal B}(T)
=\sum_{i\in G}\int_X T_{ii}\,d\mu\quad(T\ge0).
\tag{224.4}
$$
这里 $T_{ii}\in A$ 是识别后的正函数，各项非负，允许总和为无穷。

**定理 224.3（基本构造的忠实正规半有限迹）。** (224.4) 给出 $\mathcal B$ 上忠实正规半有限迹权重，其满足对任意 $Y\in\mathcal B$，
$$
\operatorname{Tr}_{\mathcal B}(Y^*Y)
=\operatorname{Tr}_{\mathcal B}(YY^*)
=\sum_{i,j\in G}\int_X |Y_{ij}|^2\,d\mu.
\tag{224.5}
$$

**证明。** 从 (224.4) 立即有正锥上的可加性和对非负实数的齐次性。若 $T\ge0$ 且迹为零，则每个对角函数的积分都是零；由积分忠实，每个 $T_{ii}=0$。故对任意单群坐标向量 $\delta_i\otimes\eta$，$\langle\delta_i\otimes\eta,T(\delta_i\otimes\eta)\rangle=0$，即 $T^{1/2}$ 湮灭该向量。此类向量线性张成稠密，所以 $T=0$，得到忠实性。

若一网 $T_\lambda\ge0$ 递增至上确界 $T\in\mathcal B$，则各对角读取也是递增趋向对应上确界：有限坐标压缩为正规，函数乘法表示正规忠实。积分正规，所以对每个 $i$ 的积分递增趋至 $\int T_{ii}$. 对任意有限个指标可将上确界与有限个非负递增网之和交换（按有向性同时逼近）；再对全部有限指标集取上确界，即得 $\operatorname{Tr}_{\mathcal B}(T)=\sup_\lambda\operatorname{Tr}_{\mathcal B}(T_\lambda)$。故迹权重正规。

对任意 $Y$，有限坐标投影 $P_F$ 递增强趋于单位，故 $Y^*P_FY$ 递增至 $Y^*Y$，其第 $j$ 对角项为 $\sum_{i\in F} Y_{ij}^*Y_{ij}$。由正规性及非负求和，
$$
\operatorname{Tr}_{\mathcal B}(Y^*Y)
=\sum_{i,j}\int_X |Y_{ij}|^2\,d\mu .
$$
考察 $YP_FY^*$ 同理，因各矩阵项在交换的函数代数中，所得非负积分和相同，给 (224.5)。这是迹权重的迹性。

最后对任意 $T\ge0$，取 $T_F=T^{1/2}P_FT^{1/2}\le T$，并随有限 $F$ 递增至 $T$。由 (224.5) 取 $Y=P_FT^{1/2}$，得到
$$
\operatorname{Tr}_{\mathcal B}(T_F)
=\operatorname{Tr}_{\mathcal B}(P_F T P_F)
\le |F|\|T\|<\infty.
$$
故每个正元由下方有限迹正元递增逼近，这就是迹权重半有限性。证毕。

例如 $\operatorname{Tr}_{\mathcal B}(e_A)=1$，而 $\operatorname{Tr}_{\mathcal B}(1)=|G|$，在群无限时等于无穷；这与 $M$ 的规范归一迹 $\tau(1)=1$ 不是同一个迹。对于非空有限 $F$，角 $P_F\mathcal B P_F$ 的归一迹就是 $\operatorname{Tr}_{\mathcal B}/|F|$，对应前面的有限系数矩阵迹。

## 224.4　基本构造的有限迹乘积公式

**定理 224.4（Jones 投影乘积的规范迹）。** 对任意 $x\in M$，
$$
\operatorname{Tr}_{\mathcal B}(x e_A x^*)=\tau(x^*x).
\tag{224.6}
$$
并且对于任意 $x,y\in M$，$x e_A y$ 属于迹可积线性域，在迹权重的线性延拓下有
$$
\operatorname{Tr}_{\mathcal B}(x e_A y)=\tau(yx).
\tag{224.7}
$$

**证明。** 取 $Y=xe_A$。它仅有单位群列可能非零，第 $i$ 项为 $\gamma_{i^{-1}}(\widehat x(i))$（式 (208.1)）。应用 (224.5)，
$$
\begin{aligned}
\operatorname{Tr}_{\mathcal B}(xe_Ax^*)
&=\operatorname{Tr}_{\mathcal B}(YY^*)\\
&=\sum_{i\in G}\int_X|\gamma_{i^{-1}}(\widehat x(i))|^2\,d\mu\\
&=\sum_i\|\widehat x(i)\|_{L^2(\mu)}^2
=\tau(x^*x).
\end{aligned}
$$
第三步使用作用保测，最后一步由规范迹表示中 $x\Omega$ 的群坐标正交分解（见命题 217.1，其证明只用一般概率保测作用）。故 (224.6) 成立且迹有限。

对于 $x e_A y$，把 $z e_A z^*$ 视为对 $z$ 的 Hermitian 二次型。上述等式给此正二次型的迹有限，因而用极化将 $x e_A y$ 表示为有限个 $(x+\omega y^*)e_A(x+\omega y^*)^*$ 的复线性组合，其中 $\omega\in\{1,-1,i,-i\}$。它因此位于有限迹正锥的复线性张成（即迹可积线性域），迹在此域上线性。对 (224.6) 同样极化，得到对应双线性项的迹为 $\tau(yx)$，故 (224.7)。例如可直接将
$$
x e_A y=\tfrac14\sum_{\omega\in\{1,-1,i,-i\}}
\omega (x+\omega y^*)e_A(x+\omega y^*)^*
$$
代入，因为交叉项的系数和分别为 $\sum_\omega\omega\overline\omega=4$ 与 $\sum_\omega\omega^2=0$，其他项系数和为零。右侧迹由 (224.6) 展开，即为所求。证毕。

这个公式说明基本构造中虽然单位具有可能无穷的迹，但夹入 Jones 投影后的原代数乘积仍具有可控、有限的迹。与第 162 章的有限拟基情形相比，这里不需要有限指数假设，因为整个基本构造由可数群矩阵单位显式描述。

## 习题

[查看本章题解](SOLUTIONS.md#第二百二十四章)

<div data-mb-exercise="ch224-ex01">

**练习 224.1（带函数矩阵单位的乘法）。** 对 $i,j,k,l\in G$ 与 $f,h\in A$，计算 $(u_i f e_Au_j^*)(u_k h e_Au_l^*)$，分别讨论 $j=k$ 和 $j\ne k$ 的情形。

</div>

<div data-mb-exercise="ch224-ex02">

**练习 224.2（有限群角的半有限迹）。** 若 $F$ 含五个群元素，$D\subset X$ 测度为 $2/5$，求投影 $\sum_{i\in F} E_{ii}\otimes\mathbf1_D$ 的 $\operatorname{Tr}_{\mathcal B}$ 以及 $P_F$ 角中的归一迹。

</div>

<div data-mb-exercise="ch224-ex03">

**练习 224.3（群酉元与 Jones 投影）。** 对任意 $g,h\in G$，计算 $\operatorname{Tr}_{\mathcal B}(u_g e_Au_h^*)$，解释它在 $g=h$ 时为一而在不同指标时为零。

</div>

<div data-mb-exercise="ch224-ex04">

**练习 224.4（有限 Fourier 和的迹）。** 在 $G=\mathbb Z$ 的概率保测交叉积中，令 $x=2u_1+3\mathbf1_Du_{-1}$，其中 $\mu(D)=1/3$。求 $xe_Ax^*$ 的基本构造迹。

</div>

<div data-mb-exercise="ch224-ex05">

**练习 224.5（半有限迹与有限原迹的对照）。** 当 $G=\mathbb Z$ 时，取 $F_n=\{-n,\ldots,n\}$。求 $\operatorname{Tr}_{\mathcal B}(P_{F_n})$，并说明其极限与原代数单位的迹 $\tau(1)$ 有何区别。

</div>
