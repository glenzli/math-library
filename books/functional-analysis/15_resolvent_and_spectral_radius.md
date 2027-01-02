# 第十五章　预解算子与谱半径

把一列数据整体右移一格，并在第一格补零。这个操作既不损失信息，也不改变 $\ell^2$ 范数，但无法得到第一格非零的输出。对有限维方阵来说，单射和满射不会分开；[第十四章](14_fredholm_alternative_and_compact_spectrum.md)也用紧性恢复了这一点。对于这样的非紧算子，即使找不到一个特征向量，也可能有许多参数让逆方程无解。它们会分布在哪里？如果同一个算子反复作用，真正决定长期放大倍数的又是什么？

## 15.1 从几何级数解逆方程

设 $X\ne\{0\}$ 为复 Banach 空间，$T\in\mathcal B(X,X)$，写 $\mathcal B(X)=\mathcal B(X,X)$，记 $I$ 为恒等算子。对于 $\lambda\in\mathbb C$，若 $\lambda I-T$ 有处处定义的有界逆，就称 $\lambda$ 属于**预解集** $\rho(T)$。在这个集合上，**预解算子**为
$$
R_T(\lambda)=(\lambda I-T)^{-1}.
$$
**谱**是补集 $\sigma(T)=\mathbb C\setminus\rho(T)$。按照[第八章定理 8.5](08_open_mapping_and_bounded_inverses.md)，若 $\lambda I-T$ 双射，其逆就有界；所以在这里，「属于谱」等价于「$\lambda I-T$ 不是双射」。只有当 $\ker(\lambda I-T)\ne\{0\}$ 时，谱点才是特征值。

当 $|\lambda|$ 大于 $\|T\|$ 时，可将 $Tu$ 视为 $\lambda u$ 的有界线性扰动，并由几何级数构造逆算子。级数应依算子范数收敛，所得逆才能给出对任意右端有效的有界线性解算子。

**引理 15.1（Neumann 级数）。** 若 $A\in\mathcal B(X)$ 且 $\|A\|<1$，则 $I-A$ 可逆，且
$$
(I-A)^{-1}=\sum_{j=0}^{\infty} A^j,\qquad
\|(I-A)^{-1}\|\le\frac{1}{1-\|A\|}.
\tag{15.1}
$$

**证明。** 由算子范数的乘积不等式，$\|A^j\|\le\|A\|^j$，其中 $A^0=I$。由于 $X$ 是 Banach 空间，[第二章定理 2.11](02_bounded_linear_operators.md)保证 $\mathcal B(X)$ 完备。因此几何级数估计使部分和在算子范数下成为 Cauchy 序列，并收敛，且极限范数不超过标量几何级数之和。把第 $N$ 个部分和从左或右乘以 $I-A$ 都得到 $I-A^{N+1}$；乘积不等式允许取范数极限，所以和算子是双侧逆。证毕。

令 $A=T/\lambda$，即得 $|\lambda|>\|T\|$ 时
$$
R_T(\lambda)=\sum_{j=0}^{\infty}\frac{T^j}{\lambda^{j+1}},
\qquad
\|R_T(\lambda)\|\le\frac{1}{|\lambda|-\|T\|}.
\tag{15.2}
$$
同样的方法可用于分析任意预解参数附近的可逆性。

**命题 15.2（预解集开，预解算子全纯）。** $\rho(T)$ 是开集。$R_T$ 在其中按算子范数复可微，且
$$
R_T(\lambda)-R_T(\mu)=(\mu-\lambda)R_T(\lambda)R_T(\mu),
\qquad
R_T'(\lambda)=-R_T(\lambda)^2
\tag{15.3}
$$
对预解集内相应参数成立。

**证明。** 取 $\mu\in\rho(T)$。分解
$$
\lambda I-T=(\mu I-T)\bigl(I+(\lambda-\mu)R_T(\mu)\bigr).
$$
若 $|\lambda-\mu|\,\|R_T(\mu)\|<1$，第二因子由引理 15.1 可逆，故 $\lambda\in\rho(T)$。在此圆盘内，展开并乘上 $R_T(\mu)$ 给出
$$
R_T(\lambda)=\sum_{j=0}^{\infty}(-1)^j(\lambda-\mu)^j R_T(\mu)^{j+1}.
$$
这首先给出 $R_T(\lambda)\to R_T(\mu)$：去掉常数项后，其余项可用从一次项开始的几何级数控制。对任意 $\lambda,\mu\in\rho(T)$，直接展开
$R_T(\lambda)\bigl((\mu I-T)-(\lambda I-T)\bigr)R_T(\mu)$，
所得正是 (15.3) 左端的差。取差商并令 $\lambda\to\mu$，由预解算子的连续性得到导数公式。证毕。

## 15.2 谱为什么至少有一点

以上仅证明了谱为有界闭集。要进一步证明谱非空，需利用 (15.2) 的无穷远处衰减估计与 (15.3) 的全纯性。以下通过有界复线性泛函将算子值函数化为标量全纯函数，从而使用单变量复分析中的 Liouville 定理。

**引理 15.3（复对偶读出范数）。** 对每个 $y\in X$，
$$
\|y\|=\sup_{\ell\in X^*,\ \|\ell\|\le1}|\ell(y)|,
\tag{15.4}
$$
这里 $X^*$ 由有界复线性泛函组成。

**证明。** 上界来自泛函范数，$y=0$ 时等式立即成立。若 $y\ne0$，在复直线 $\mathbb C y$ 上定义 $f_0(ay)=a\|y\|$。把 $\operatorname{Re}f_0$ 看成实线性泛函，用[第四章的实 Hahn–Banach 延拓](04_hahn_banach_real_extension.md)延拓为整个 $X$ 上的实线性泛函 $u$，并保持 $\|u\|\le1$。令 $\ell(x)=u(x)-i u(ix)$。有 $\ell(ix)=i\ell(x)$，加上实线性即知 $\ell$ 复线性；在 $\mathbb C y$ 上它等于 $f_0$。又因 $\operatorname{Re}\ell=u$，
$$
|\ell(x)|=\max_{\theta\in\mathbb R}\operatorname{Re}\ell(e^{i\theta}x)
=\max_{\theta\in\mathbb R}u(e^{i\theta}x)\le\|x\|.
$$
故 $\ell$ 满足范数约束，并使 $|\ell(y)|=\|y\|$，等号得证。

**定理 15.4（谱的紧性与非空性）。** $\sigma(T)$ 非空、紧，且包含在 $\{\lambda\in\mathbb C:|\lambda|\le\|T\|\}$ 中。

**证明。** 闭性由命题 15.2 得到，有界性由 (15.2) 得到，因此谱紧。若谱为空，则对任意 $x\in X$ 和 $\ell\in X^*$，函数 $g(\lambda)=\ell(R_T(\lambda)x)$ 在整个复平面上全纯，因为取 $A\mapsto\ell(Ax)$ 是有界复线性操作，可移过范数差商。由 (15.2)，$g(\lambda)\to0$ 当 $|\lambda|\to\infty$；而在任一闭圆盘内，连续性保证 $g$ 有界。按《复分析》第四章定理 4.8的 Liouville 定理，$g$ 恒等于零。既然所有这样的 $\ell$ 都读出零，引理 15.3 迫使每个 $R_T(\lambda)x=0$。但当 $X\ne\{0\}$ 时，零算子不能是 $\lambda I-T$ 的逆，矛盾。证毕。

这个证明依赖把参数放到整个复平面。如果只在实轴上检查，例如 $\mathbb R^2$ 上旋转 $90^\circ$，$\det(\lambda I-T)=\lambda^2+1$ 对每个实数 $\lambda$ 都非零；在复化空间上才出现谱点 $i$ 和 $-i$。

## 15.3 一个没有特征值的闭圆盘

若存在单位向量列 $x^{(n)}$，使 $\|(\lambda I-T)x^{(n)}\|\to0$，称 $\lambda$ 为**近似特征值**。它必为谱点：若有有界逆，则 $1\le\|R_T(\lambda)\|\,\|(\lambda I-T)x^{(n)}\|$，而右端趋于零，矛盾。近似特征值不必为特征值。另一方面，不可逆性也可能仅由非满射性产生，并不一定存在上述近似特征向量列。

**例题 15.5（右移算子的谱）。** 设 $X=\ell^2(\mathbb N_0;\mathbb C)$，其中 $\mathbb N_0=\{0,1,2,\ldots\}$，$e_j$ 为第 $j$ 个单位向量。令 $S(x_0,x_1,\ldots)=(0,x_0,x_1,\ldots)$。求谱、特征值与近似特征值。

**解。** $S$ 为等距算子，故 $\|S\|=1$，闭单位圆盘之外的点均不在谱中。若 $Sx=\lambda x$ 且 $\lambda\ne0$，由零号坐标得 $x_0=0$，再由递推的各个坐标等式得到 $x_j=0$；当 $\lambda=0$ 时，由等距性同样只能有 $x=0$。因此不存在特征值。

若 $|\lambda|<1$，令
$$
\phi_\lambda(y)=\sum_{j=0}^{\infty}\lambda^j y_j .
$$
由 Cauchy–Schwarz 不等式，级数绝对收敛，定义有界泛函，且 $\phi_\lambda(e_0)=1$。换指标得 $\phi_\lambda(Sx)=\lambda\phi_\lambda(x)$，故 $\phi_\lambda$ 消去 $(\lambda I-S)X$；于是 $e_0$ 不在值域中，$\lambda$ 属于谱。另一方面，
$$
\|(\lambda I-S)x\|\ge\|Sx\|-|\lambda|\|x\|=(1-|\lambda|)\|x\|.
$$
所以这些点都不是近似特征值。对 $\lambda=0$，上面的 $\phi_0$ 就是取第一格。

若 $|\lambda|=1$，取
$$
x^{(N)}=\frac{1}{\sqrt N}\sum_{j=0}^{N-1}\lambda^{-j}e_j
\qquad(N\ge1).
$$
该向量的范数为 $1$；在 $(\lambda I-S)x^{(N)}$ 中，中间各坐标相消，仅余第 $0$ 与第 $N$ 个坐标，其模均为 $1/\sqrt N$。因此残差范数为 $\sqrt{2/N}\to0$，故单位圆周上的每个点均为近似特征值。结合前面的结论，谱为闭单位圆盘，近似特征值集合为单位圆周，特征值集合为空。

闭单位圆盘的内部谱点对应非满射性，但不是近似特征值；在单位圆周上则存在单位范数的近似齐次解。有限维方阵与此不同，不可逆性直接推出存在非零的齐次解。

## 15.4 从谱的边缘读出幂的增长率

由定理 15.4，**谱半径** $r(T)=\max_{\lambda\in\sigma(T)}|\lambda|$ 有定义，且 $r(T)\le\|T\|$。单次作用的算子范数不能直接决定反复作用的渐近增长率。以下利用预解算子的幂级数及复分析的系数估计，将谱半径与各次幂的算子范数联系起来。

**定理 15.6（Gelfand 谱半径公式）。** 每个 $T\in\mathcal B(X)$ 都满足
$$
r(T)=\lim_{n\to\infty}\|T^n\|^{1/n}
=\inf_{n\ge1}\|T^n\|^{1/n}.
\tag{15.5}
$$

**证明。** 先令 $a=\inf_{n\ge1}\|T^n\|^{1/n}$。若某个 $T^k=0$，则以后各次幂也为零，所给极限为 $a=0$。否则固定 $k\ge1$，写 $n=mk+j$，$0\le j<k$。取 $C_k=\max_{0\le j<k}\|T^j\|$，则
$$
\|T^n\|\le C_k\|T^k\|^m.
$$
取 $n$ 次方根并令 $n\to\infty$，因 $m/n\to1/k$，得到 $\limsup_n\|T^n\|^{1/n}\le\|T^k\|^{1/k}$。对 $k$ 取下确界，同时每项至少为 $a$，所以极限存在且等于 $a$。

当 $|\lambda|>a$ 时，选 $a<q<|\lambda|$。对所有充分大的 $n$，有 $\|T^n\|\le q^n$，故 $\sum_{n\ge0}T^n/\lambda^{n+1}$ 在算子范数下收敛。从任一边把部分和乘上 $\lambda I-T$ 得到 $I-T^{N+1}/\lambda^{N+1}$，余项趋于零。因此 $\lambda\in\rho(T)$，即 $r(T)\le a$。

再取任意 $s>r(T)$。令 $F(z)=(I-zT)^{-1}$，则在包含闭圆盘 $|z|\le1/s$ 的开集上有定义：$z=0$ 时 $F=I$，而 $z\ne0$ 时，$|z|^{-1}>r(T)$ 的点满足 $F(z)=z^{-1}R_T(z^{-1})$。因此 $F$ 在这些非零点全纯；在零点附近，(15.1) 给出范数收敛的级数 $F(z)=\sum_{n\ge0}z^nT^n$，且
$$
\left\|\frac{F(z)-I}{z}-T\right\|
\le\frac{|z|\,\|T\|^2}{1-|z|\,\|T\|}\longrightarrow0
\qquad(z\to0,\ z\ne0).
$$
所以 $F$ 在 $0$ 也复可微。设
$$
M_s=\max_{|z|=1/s}\|F(z)\|<\infty .
$$
任取 $\|x\|\le1$ 与 $\|\ell\|\le1$，标量全纯函数 $\ell(F(z)x)$ 在 $0$ 处的幂级数系数为 $\ell(T^nx)$。对半径 $1/s$ 的圆用《复分析》第四章命题 4.5的 Cauchy 系数界，得到 $|\ell(T^nx)|\le M_s s^n$。用 (15.4) 对 $\ell$ 取上确界，再对 $x$ 取上确界，便有 $\|T^n\|\le M_s s^n$。取 $n$ 次方根并令 $n\to\infty$，得 $a\le s$。让 $s$ 从上方趋向 $r(T)$，得到 $a\le r(T)$，包括 $r(T)=0$ 的情况。证毕。

对方程 $u=f+Tu$，由谱半径公式可知，比 $\|T\|<1$ 更弱的条件 $r(T)<1$ 已足以保证迭代收敛。任取 $r(T)<q<1$，由极限存在性可取 $N_0$，使 $n\ge N_0$ 时 $\|T^n\|\le q^n$。以 $u_0=0$ 为初始值作迭代 $u_{n+1}=f+Tu_n$，归纳得 $u_n=\sum_{j=0}^{n-1}T^jf$。该级数收敛到 $u=(I-T)^{-1}f$，且当 $n\ge N_0$ 时，截断误差不超过 $q^n\|f\|/(1-q)$。有限个初始迭代步骤的放大不影响渐近收敛。对于右移算子，各次作用均保持范数，$\|S^n\|=1$，与其闭单位圆盘谱的谱半径一致。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1（对角线漏掉一个极限点）。** 在复 $\ell^2(\mathbb N_0)$ 上，令 $De_j=(1-1/(j+1))e_j$。求 $\sigma(D)$ 和全部特征值。再证明 $I-D$ 的值域稠密，但不等于整个空间；明确给出一个到不了的右端。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2（多项式怎样搬动谱）。** 对复系数多项式 $p$，用算子幂定义 $p(T)$。证明 $\sigma(p(T))=\{p(\lambda):\lambda\in\sigma(T)\}$。可以先证明有限个两两可交换的算子之积可逆当且仅当每一个因子都可逆。再求例题 15.5 的 $\sigma(S^2-I)$。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3（谱的边界都有小残差）。** 证明对 $\mu\in\rho(T)$，有 $\|R_T(\mu)\|\ge1/\operatorname{dist}(\mu,\sigma(T))$，其中距离指到谱的最短复平面距离。由此证明：若 $\lambda$ 属于 $\sigma(T)$ 的边界，则可以找到单位向量列 $x^{(n)}$，使 $(\lambda I-T)x^{(n)}\to0$。提示：从预解集靠近 $\lambda$，并选取读出至少一半预解算子范数的输入。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4（首步放大不妨碍收敛）。** 在带欧氏范数的 $\mathbb C^2$ 上，令 $T=\begin{pmatrix}1/2&4\\0&1/2\end{pmatrix}$。说明 $\|T\|>1$、$r(T)=1/2$，写出 $T^n$ 的显式公式。对 $f=(0,1)$，求从零开始的迭代 $u_{n+1}=f+Tu_n$ 的极限，并用 $T^n$ 给出第 $n$ 步的误差向量。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5（谱只有零但幂永不为零）。** 在复 $\ell^2(\mathbb N_0)$ 上定义 $We_j=(j+1)^{-1}e_{j+1}$。说明它延拓为有界算子，计算 $\|W^n\|$、$\sigma(W)$，并判断 $0$ 是否为特征值。说明为什么谱半径为零并不意味着某一次幂等于零。

</div>
