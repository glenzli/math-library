# 第四十五章　二分分数势算子的范数提升与 Hardy–Littlewood–Sobolev 型界

前两章利用 Haar 基研究了二分超度量下的分数能量与热半群。现在由类似的层乘子构造一个正积分算子，研究它能否把一个仅有低次可积性的函数变成更高次可积的函数。这里不直接调用欧氏空间上的分数积分定理，而用二分层均值和极大函数给出证明，并用集中于小格的函数检验临界指数。

## 45.1　正核与精确 Haar 乘子

沿用第四十三、四十四章的 $\mathcal D_j,I_j(x),E_j,D_j=E_{j+1}-E_j$ 及超度量 $\delta_d(x,y)$。在 $[0,1)$ 的 Lebesgue 概率测度下取 $0<\alpha<1$，令 $r=2^{-\alpha}$，定义二分分数势算子
$$
 J_\alpha f=(1-r)\sum_{j\ge0}r^j E_j f.
 \tag{45.1}
$$
对每个 $1\le p\le\infty$，由于 $E_j$ 在 $L^p$ 收缩且权重非负和为一，级数在算子范数内收敛，定义 $L^p$ 上的收缩算子。它保非负和常数；在 $L^2$ 中自伴。

对第 $k$ 层 Haar 细节，$E_jD_k=0$ 当 $j\le k$，而 $E_jD_k=D_k$ 当 $j\ge k+1$。因此
$$
 J_\alpha E_0=E_0,\qquad
 J_\alpha D_k=r^{k+1}D_k.
 \tag{45.2}
$$
特别 $J_\alpha$ 不是第四十三章中零均值算子 $L_s$ 的直接负幂：这里常数特征值是一，层乘子是精确的几何级数。这一规范化便于证明正核。

对 $x\ne y$，若最小共同二分格在第 $m$ 层，则其核具有有限求和式
$$
 \begin{aligned}
 j_\alpha(x,y)&=(1-r)\sum_{j\ge0}r^j2^j
                       \mathbf1_{\{I_j(x)=I_j(y)\}}\\
 &=(1-2^{-\alpha})\sum_{j=0}^m 2^{(1-\alpha)j}.
 \end{aligned}
 \tag{45.3}
$$
由于 $2^{1-\alpha}>1$，这给常数 $c_\alpha,C_\alpha>0$ 使
$$
 c_\alpha\delta_d(x,y)^{\alpha-1}
 \le j_\alpha(x,y)\le C_\alpha\delta_d(x,y)^{\alpha-1}.
 \tag{45.4}
$$
例如下界取最后一项，得到 $c_\alpha=1-2^{-\alpha}$；上界把有限等比和界为末项乘 $1/(1-2^{-(1-\alpha)})$。其每行积分为一，由逐项非负核及各均值核行积分一得出。对 $f\ge0$，Tonelli 给 $J_\alpha$ 的核表示；对一般 $f\in L^1$，先应用 $|f|$，其积分有限几乎处处（对称核且行积分一使总积分等于 $\|f\|_1$），于是线性推广。对角线处可取任意值而不影响积分。可积性来自各行的归一化，不是对角处核有界。

## 45.2　二分极大函数的强弱估计

定义 $Mf(x)=\sup_{j\ge0}E_j|f|(x)$。若 $f\in L^1$，对 $t>0$，从根向细层选出均值首次超过 $t$ 的区间。这些区间两两不交并覆盖 $\{Mf>t\}$；对各区间 $I$ 有 $t|I|<\int_I|f|$。故
$$
 |\{Mf>t\}|\le\frac1t\int_{\{Mf>t\}}|f|
                    \le\frac{\|f\|_1}{t}.
 \tag{45.5}
$$
这里区间最多可数，所有取并均可测；若根本身超阈值则根就是唯一的首达区间。

对 $p>1$，把 $|f|$ 分为在 $|f|>t/2$ 和其补集上的两部分。后一部分的均值不超过 $t/2$，由次可加性及 (45.5) 得
$$
 |\{Mf>t\}|\le\frac2t\int_{\{|f|>t/2\}}|f(x)|\,dx .
$$
将其代入层蛋糕恒等式并用 Tonelli，
$$
 \begin{aligned}
 \int (Mf)^p
 &=p\int_0^\infty t^{p-1}|\{Mf>t\}|\,dt\\
 &\le2p\int |f(x)|\int_0^{2|f(x)|}t^{p-2}\,dt\,dx
 =\frac{2^p p}{p-1}\|f\|_p^p .
 \end{aligned}
 \tag{45.6}
$$
这提供所需的强 $L^p$ 界，虽未追求最优常数。

## 45.3　从低层高层拆分得到分数积分

**引理 45.1（Hedberg 型点态估计）。** 若 $1\le p<1/\alpha$ 且 $f\in L^p$，则几乎处处
$$
 |J_\alpha f(x)|\le C_{\alpha,p}
       \|f\|_p^{\alpha p}(Mf(x))^{1-\alpha p}.
 \tag{45.7}
$$

**证明。** 令 $A=\|f\|_p$，$B=Mf(x)$，在 $B<\infty$ 的点上讨论（由 (45.5) 知几乎处处有限）。若 $A=0$ 结论平凡；若 $B\le A$，直接从 (45.1) 得 $|J_\alpha f(x)|\le B\le A^{\alpha p}B^{1-\alpha p}$（包括 $B=0$）。

若 $B>A$，取 $N\ge0$ 满足 $2^{N/p}\le B/A<2^{(N+1)/p}$。对 $j\le N$，由 Hölder 不等式，
$$
 E_j|f|(x)\le 2^{j/p}A .
$$
因为 $1/p-\alpha>0$，粗层权和可界为
$$
 (1-r)\sum_{j=0}^N r^jE_j|f|(x)
 \le C_{\alpha,p}A2^{N(1/p-\alpha)}
 \le C_{\alpha,p}A^{\alpha p}B^{1-\alpha p}.
$$
另一方面，对 $j>N$ 全部均值不超过 $B$，故细层权和至多 $Br^{N+1}$。由 $B/A<2^{(N+1)/p}$ 得 $Br^{N+1}\le A^{\alpha p}B^{1-\alpha p}$。相加得 (45.7)。证毕。

**定理 45.2（二分分数积分的范数提升）。** 当 $1<p<1/\alpha$ 且 $1/q=1/p-\alpha$ 时，
$$
 \|J_\alpha f\|_q\le C_{\alpha,p}\|f\|_p .
 \tag{45.8}
$$
当 $p=1$，令 $q=1/(1-\alpha)$，则弱型估计
$$
 |\{|J_\alpha f|>t\}|\le C_\alpha
              \left(\frac{\|f\|_1}{t}\right)^q
 \quad(t>0)
 \tag{45.9}
$$
成立。

**证明。** 强型条件下 $q(1-\alpha p)=p$。将 (45.7) 提到 $q$ 次幂并积分，再用 (45.6)，得到
$$
 \|J_\alpha f\|_q
 \le C_{\alpha,p}\|f\|_p^{\alpha p}\|Mf\|_p^{1-\alpha p}
 \le C'_{\alpha,p}\|f\|_p .
$$
弱型时，若 $A=\|f\|_1>0$，(45.7) 蕴含 $|J_\alpha f|>t$ 的点上 $Mf>(t/(C_\alpha A^\alpha))^{1/(1-\alpha)}$。用 (45.5) 界这一集合测度，得到 $C_\alpha' (A/t)^{1/(1-\alpha)}$；若 $A=0$ 则平凡。证毕。

## 45.4　尖锐指数与强型端点的失败

取 $I_n=[0,2^{-n})$，$f_n=2^{n/p}\mathbf1_{I_n}$，则 $\|f_n\|_p=1$。在 $I_n$ 上，由 (45.1) 的第 $n$ 项，
$$
 J_\alpha f_n\ge(1-r)2^{n(1/p-\alpha)} .
$$
若 $q'>q$（包括 $q'=\infty$，令 $1/q'=0$），便有
$$
 \|J_\alpha f_n\|_{q'}
    \ge (1-r)2^{n(1/p-\alpha-1/q')}\longrightarrow\infty .
 \tag{45.10}
$$
所以当 $1<p<1/\alpha$ 时 (45.8) 的目标指数不可增大。

对于 $p=1$，取 $f_n=2^n\mathbf1_{I_n}$。在环层 $I_j\setminus I_{j+1}$（$0\le j<n$）上，$E_k f_n=2^k$ 当 $k\le j$，其余均值为零。故该层的 $J_\alpha f_n$ 至少为 $(1-r)2^{(1-\alpha)j}$，而测度为 $2^{-j-1}$。取临界 $q=1/(1-\alpha)$，每个环层对 $q$ 次范数至少贡献 $(1-r)^q/2$。相加给
$$
 \|J_\alpha f_n\|_q^q\ge \frac n2(1-r)^q\longrightarrow\infty.
 \tag{45.11}
$$
因此弱型端点 (45.9) 不能统一提升为强型。这个失败的原因是多个不同尺度环层都贡献同阶质量，而不仅是最深小格本身。

## 习题

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 设 $\alpha=1/2$，$f=3+h_I$，其中 $I$ 为第三层二分区间。求 $J_\alpha f$。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 设 $\alpha=1/2$，分别计算最小共同区间在第零层和第一层时 $j_\alpha(x,y)$，并验证比值。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 取 $f=2^n\mathbf1_{I_n}$。明确写出 $Mf$ 在每个环层 $I_j\setminus I_{j+1}$（$j<n$）和最内 $I_n$ 上的值，说明弱 $(1,1)$ 常数一不能任意减小。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 设 $\alpha=1/4,p=2$，求定理45.2 的目标指数。以 $f_n=2^{n/2}\mathbf1_{I_n}$ 证明不存在统一 $L^2\to L^6$ 界，并写出随 $n$ 的下界。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 设 $\alpha=1/3$，取 $f_n=2^n\mathbf1_{I_n}$，计算弱端点目标指数，并用各环层明确证明相应强范数不一致有界。

</div>
