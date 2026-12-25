# 第五十二章　多个主奇点怎样共同决定系数

在 $z=1$ 附近，$\sqrt{1-z^2}$ 与 $\sqrt{2}\sqrt{1-z}$ 有同一个平方根首项，第二个函数却在每个充分大的下标都有非零系数，而第一个函数的奇数项全为零。差别出在同一个收敛圆的另一端：$z=-1$ 也有一个平方根奇点，它在第 $n$ 项上带来的相位是 $(-1)^n$。如果再加一个只在 $z=1$ 有较弱奇点的项，原本消失的奇数项就会显出另一种增长阶。

[第四章](04_transfer_square_root_coefficients.md)算出了单个幂函数的系数，[第十章](10_rooted_tree_singular_expansion.md)在根树例子中证明了单点余项估计。将这两件事合起来，可以从一个局部展开得到系数的带误差估计。要同时处理几个奇点，还要回答一个问题：减掉某点的奇异项后，它通常会在别的点留下一段解析函数。每个点留下的这些项都要纳入同一次取系数。

## 52.1 从局部模型直接取系数

记 $[x^n]$ 为在 $x=0$ 展开的第 $n$ 个 Taylor 系数。对 $\alpha\in\mathbb R$，约定 $(1-x)^\alpha=\exp(\alpha\operatorname{Log}(1-x))$。这里 $\operatorname{Log}$ 是去掉非正实轴的主值对数，在 $1$ 处取值 $0$。以 $w=1-x$ 表示离奇点的局部变量，下面使用 $w^\alpha$ 和 $w^\alpha\operatorname{Log}w$ 以及它们的有限线性组合。替换 $x=z/\rho$，其中 $\rho\in\mathbb C\setminus\{0\}$，会给第 $n$ 个系数乘上 $\rho^{-n}$。这也是不同主奇点产生不同相位的来源。

**命题 52.1（幂及带一个对数的模型）。** 设 $\alpha$ 是固定实数。若 $\alpha\notin\mathbb Z_{\ge0}$，则
$$
\begin{aligned}
[x^n](1-x)^\alpha
 &=\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}\bigl(1+O(n^{-1})\bigr),\\
[x^n](1-x)^\alpha\operatorname{Log}(1-x)
 &=-\frac{n^{-\alpha-1}\log n}{\Gamma(-\alpha)}
     +O(n^{-\alpha-1}).
\end{aligned}
$$
若 $\alpha=m\in\mathbb Z_{\ge0}$，则 $(1-x)^m$ 是多项式，且对每个 $n>m$，
$$
[x^n](1-x)^m\operatorname{Log}(1-x)
=(-1)^{m+1}\frac{m!}{n(n-1)\cdots(n-m)}.
$$

**证明。** 记 $a_n(\alpha)=[x^n](1-x)^\alpha$。对非整数指数，第一式就是定理 4.6。对 $\alpha=-k$、$k$ 为正整数，$\binom{n+k-1}{k-1}$ 是 $k$ 个几何级数乘积的系数，其首项为 $n^{k-1}/(k-1)!$，相对误差为 $O(n^{-1})$，且 $\Gamma(k)=(k-1)!$。

要得到对数模型，可对 $a_n(\alpha)$ 作参数微分。具体地，在固定的 Cauchy 圆 $|x|=r$、$0<r<1$ 上，$\operatorname{Log}(1-x)$ 有界，$(\exp(h\operatorname{Log}(1-x))-1)/h$ 在该圆上一致趋于 $\operatorname{Log}(1-x)$。因此对每个固定 $n$，可把差商的极限移进 Cauchy 积分，得到
$$
a_n'(\alpha)=[x^n](1-x)^\alpha\operatorname{Log}(1-x).
$$
这里微分的是精确系数。命题 4.2 的导数计算对任意实数 $\alpha$ 都给出
$$
a_n(\alpha)=\frac1{n!}\prod_{j=0}^{n-1}(j-\alpha).
$$
若 $\alpha\notin\mathbb Z_{\ge0}$，乘积没有零因子，故
$$
a_n'(\alpha)=-a_n(\alpha)\sum_{j=0}^{n-1}\frac1{j-\alpha}.
$$
对于固定 $\alpha$，充分大的 $j$ 满足 $(j-\alpha)^{-1}=j^{-1}+O(j^{-2})$，二次倒数可求和，故该和是 $\log n+O(1)$。代入第一式即得带对数的估计。

若 $\alpha=m\in\mathbb Z_{\ge0}$ 且 $n>m$，恰有因子 $m-\alpha$ 在 $\alpha=m$ 为零。乘积求导只剩这一项的导数乘以其余因子，结果为 $(-1)^{m+1}m!(n-m-1)!/n!$，也就是所列公式。特别地，纯对数的精确系数是 $[x^n]\operatorname{Log}(1-x)=-1/n$（$n\ge1$）。

## 52.2 一个主奇点：用复域余项保证常数

**定理 52.2（单点传递）。** 设 $|\rho|=R>0$。设 $F$ 在第十章的 $\Delta$ 域经 $x\mapsto\rho x$ 得到的区域内解析，即存在 $R_*>R$ 和 $0<\theta<\pi/2$，使 $F$ 在
$$
\{z:|z|<R_*,\ z\ne\rho,\ |\arg(z/\rho-1)|>\theta\}
$$
上解析。设 $\beta$ 是固定实数，$A$ 在 $\rho$ 的一个开圆盘内解析，$M(w)$ 为第 52.1 节中模型的有限线性组合。假定在上述区域内 $z\to\rho$ 时有一致估计
$$
F(z)=A(z)+M(1-z/\rho)+O(|1-z/\rho|^\beta).
$$
则
$$
[z^n]F(z)=\rho^{-n}[x^n]M(1-x)+O(R^{-n}n^{-\beta-1}).
$$

**证明。** 取整数 $d=\max(0,\lceil\beta\rceil)$。若 $d>0$，将 $A$ 在 $\rho$ 的 Taylor 多项式保留到 $d-1$ 次，记作 $P$；若 $d=0$，令 $P=0$。两种情形都给出 $A(z)-P(z)=O(|1-z/\rho|^\beta)$，后一种用到 $\beta\le0$ 时解析函数局部有界。于是
$$
g(x)=F(\rho x)-M(1-x)-P(\rho x)
$$
在归一化的 $\Delta$ 域内解析，并且 $g(x)=O(|1-x|^\beta)$。由引理 10.3，$[x^n]g=O(n^{-\beta-1})$。多项式 $P$ 对充分大的 $n$ 没有系数贡献，再将 $x$ 换回 $z/\rho$ 即得结论。

例如只保留一个模型 $c(1-z/\rho)^\alpha$，其中 $c\ne0$、$\alpha\notin\mathbb Z_{\ge0}$，且余项的 $\beta>\alpha$，就可用命题 52.1 得到系数首项 $c\rho^{-n}n^{-\alpha-1}/\Gamma(-\alpha)$。在 $z=\rho$ 处理得再仔细，也仍要检查整个取系数区域。比如 $(1-z)/(1+z)$ 在 $z=1$ 附近是 $O(1-z)$，但在 $z=-1$ 还有一个极点，无法延拓到单点 $\Delta$ 域。它的第 $n$ 项为 $2(-1)^n$（$n\ge1$），因此不能用 $z=1$ 的局部界来估计这串系数。

**例 52.3（单圈图的对数奇点）。** 设 $u_n$ 是 $n$ 点带标号单圈图的总数。以第十章的根树函数 $T$ 及其主奇点 $\rho=e^{-1}$ 为记号，由定理 16.1，
$$
U(z,1)=\sum_{n\ge3}u_n\frac{z^n}{n!}
=-\frac12\operatorname{Log}(1-T(z))-\frac{T(z)}2-\frac{T(z)^2}4.
$$
在 $|z|<\rho$，根树系数非负，故 $|T(z)|\le T(|z|)<1$，对数在这里取原点处为零的分支。要延拓这个对数，先在 $\rho$ 附近令 $w=1-z/\rho$。式 (10.2) 给出
$$
1-T(z)=\sqrt{2}\,w^{1/2}\bigl(1+O(|w|^{1/2})\bigr).
$$
在 $\Delta$ 域内有 $|\arg w|<\pi-\theta$。缩小近旁圆盘，括号内的因子可以取辐角绝对值小于 $\theta/4$，故 $1-T(z)$ 在右半平面。离开这个近旁圆盘，$|z|\le\rho$ 上余下的紧集满足 $|T|<1$，其中圆周上的严格界来自命题 10.1。将外侧延拓的厚度取小，仍在那部分保持 $|T|<1$。所以在同一个缩小的 $\Delta$ 域上，可以处处用右半平面的对数。

近 $\rho$ 的展开因此是
$$
U(z,1)=-\frac14\operatorname{Log}w-\frac14\log 2-\frac34+O(|w|^{1/2}).
$$
常数对大 $n$ 不贡献系数，纯对数的精确系数与定理 52.2 给出
$$
\frac{u_n}{n!}=\frac{\rho^{-n}}{4n}+O(\rho^{-n}n^{-3/2}).
$$
所以 $u_n=\frac{\sqrt{2\pi}}4\,n^{n-1/2}(1+O(n^{-1/2}))$，最后一步用了 $n!$ 的 Stirling 公式。这里的 $1/4$ 来自圈生成函数的 $1/2$ 与根树平方根指数的 $1/2$，两者在取对数后相乘。

## 52.3 同一收敛圆上的有限个缺口

设 $\rho_1,\ldots,\rho_s$ 为互异的复数，$s\ge1$，模都等于 $R>0$。取 $R_*>R$ 和 $0<\theta<\pi/2$。现在把同一个圆盘沿每个 $\rho_j$ 的外向半径开一个角缺口，定义
$$
D=\{z:|z|<R_*,\ z\ne\rho_j,\ |\arg(z/\rho_j-1)|>\theta
       \ \text{对所有 }1\le j\le s\}.
$$
由于 $|z|<R$ 时各个 $z/\rho_j-1$ 都在左半平面，$D$ 包含原 Taylor 圆盘。每个 $w_j=1-z/\rho_j$ 都避开非正实轴，所以关于 $w_j$ 的模型在 $D$ 上解析。此外，其他点的模型 $M_k(1-z/\rho_k)$ 在 $\rho_j$ 附近解析（$k\ne j$），因为 $\rho_j$ 不在从 $\rho_k$ 沿外向半径伸出的割线上。

**引理 52.4（多个缺口的余项界）。** 设 $g$ 在 $D$ 上解析，在每个 $\rho_j$ 附近一致满足 $g(z)=O(|1-z/\rho_j|^{\beta_j})$，其中 $\beta_j$ 是固定实数，则
$$
[z^n]g(z)=O\left(R^{-n}\sum_{j=1}^s n^{-\beta_j-1}\right).
$$

**证明。** 先以 $z=Rx$ 归一化，故只需在 $R=1$ 时证明。取一个固定角 $\omega\in(\theta,\pi/2)$。若某点写作 $z=\rho_j(1+re^{i\phi})$，其中 $r\ge0$、$|\phi|\le\omega$，则 $|z|\ge1+r\cos\omega$。所以在 $|z|\le1+\delta$ 内，扩大到角度 $\omega$ 的缺口只会在距 $\rho_j$ 不超过 $\delta/\cos\omega$ 的位置出现。取 $\delta>0$ 充分小，使外圆仍在给定半径内，各个这样的邻域两两不交，并且落入相应的局部余项估计范围。

将 Cauchy 轮廓从小圆外推到 $|z|=1+\delta$。在各个缺口处，沿 $z=\rho_j(1+re^{\pm i\omega})$ 的两条射线绕行，再用 $|z-\rho_j|=1/n$ 上经过靠原点一侧的圆弧接起两条射线。对足够大的 $n$，这些改动相互分离，且都在 $D$ 内。轮廓是外圆盘去掉各缺口及各半径 $1/n$ 的小圆盘后的边界，围住 $0$。它与原来的小圆之间没有穿过奇点，故 Cauchy 积分的值不变。

每个缺口的估计与引理 10.3 相同，因为旋转 $z\mapsto z/\rho_j$ 不改变 $|z|$。内侧圆弧长度是 $O(n^{-1})$，函数的模为 $O(n^{-\beta_j})$，且 $|z|^{-n-1}\le(1-1/n)^{-n-1}$ 一致有界。两条射线上的模有下界 $1+r\cos\omega$，故其贡献的绝对值不超过常数乘
$$
\int_{1/n}^{\delta/\cos\omega} r^{\beta_j}e^{-cnr}\,dr
\ \le\ n^{-\beta_j-1}\int_1^\infty t^{\beta_j}e^{-ct}\,dt
\qquad(c>0).
$$
外圆余下的部分是 $D$ 中的紧集，其贡献为 $O((1+\delta)^{-n})$。把有限个缺口的误差相加，再恢复尺度 $R$，即得所求界。

**定理 52.5（多个主奇点的局部展开传递）。** 设 $F$ 在上述 $D$ 上解析，并且对于每个 $j$，沿 $D$ 趋近 $\rho_j$ 时有一致展开
$$
F(z)=A_j(z)+M_j(1-z/\rho_j)+O(|1-z/\rho_j|^{\beta_j}),
$$
其中 $\beta_j\in\mathbb R$ 固定，$A_j$ 在 $\rho_j$ 的一个开圆盘内解析，$M_j$ 为第 52.1 节中的有限模型组合，允许是零。则
$$
[z^n]F(z)=
\sum_{j=1}^s \rho_j^{-n}[x^n]M_j(1-x)
+O\left(R^{-n}\sum_{j=1}^s n^{-\beta_j-1}\right).
$$

**证明。** 减去全部模型
$$
M(z)=\sum_{j=1}^s M_j(1-z/\rho_j).
$$
在 $\rho_j$ 附近，$F-M$ 的解析部分变为
$$
B_j(z)=A_j(z)-\sum_{k\ne j}M_k(1-z/\rho_k).
$$
其他模型在该点解析，因此 $B_j$ 也解析。令 $d_j=\max(0,\lceil\beta_j\rceil)$。要保住余项的阶，需找到同一个多项式 $P$，使 $P$ 在每个 $\rho_j$ 处与 $B_j$ 的导数匹配到 $d_j-1$ 阶。对 $d_j=0$ 的点无匹配条件，因为有界函数已经是 $O(|1-z/\rho_j|^{\beta_j})$。

设 $d=\sum_jd_j$。若 $d=0$，取 $P=0$。否则，次数低于 $d$ 的多项式构成 $d$ 维复向量空间，所有需指定的导数值也构成 $d$ 维空间。取这些导数的线性映射是单射：若所有指定导数都为零，多项式就被 $\prod_j(z-\rho_j)^{d_j}$ 整除，而该乘积次数为 $d$。低于 $d$ 次的核元素只可能为零。因此映射是满射，所需的 $P$ 存在。它就是各点的多点 Hermite 插值多项式。

Taylor 估计给出 $B_j-P=O(|1-z/\rho_j|^{d_j})=O(|1-z/\rho_j|^{\beta_j})$。故 $F-M-P$ 可用引理 52.4。多项式 $P$ 对足够大的 $n$ 没有系数贡献；$M$ 中各项的系数由缩放公式给出，合并即为结论。

单点余项与多点叠加的经典背景可参阅 [Flajolet 与 Odlyzko，*Singularity Analysis of Generating Functions*（1990），§2 定理 1](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf) 与 [Flajolet 与 Sedgewick，*Analytic Combinatorics*（2009），§VI.5 定理 VI.5](https://algo.inria.fr/flajolet/Publications/book.pdf#page=414)。此处的系数模型、有限个缺口的估计与解析项插值均已在书内证明。

## 52.4 同一圆上的相位可以消掉一整阶

**例 52.6（偶数项见平方根，奇数项见更弱的奇点）。** 设
$$
F(z)=\sqrt{1-z^2}+(1-z)^{3/2}.
$$
平方根在原点取 $1$，第一个加数可写成 $(1-z)^{1/2}(1+z)^{1/2}$，所以 $F$ 在 $1,-1$ 的双缺口域内解析。令 $w_+=1-z$、$w_-=1+z$。靠近任一点，第一项都是
$$
w_\pm^{1/2}\sqrt{2-w_\pm}
=\sqrt2\, w_\pm^{1/2}-\frac{\sqrt2}{4}w_\pm^{3/2}
  +O(|w_\pm|^{5/2}).
$$
第二项在 $1$ 处给一个额外的 $w_+^{3/2}$，在 $-1$ 处则解析。记 $b_n=[x^n](1-x)^{1/2}$，$c_n=[x^n](1-x)^{3/2}$。用定理 52.5 的 $\beta_+=\beta_-=5/2$，得到
$$
[z^n]F(z)
=\sqrt2(1+(-1)^n)b_n+
\left(1-\frac{\sqrt2}{4}(1+(-1)^n)\right)c_n+O(n^{-7/2}).
$$
若 $n$ 为偶数，首项由 $b_n$ 给出，等于 $-\sqrt{2/\pi}\,n^{-3/2}$，加法误差是 $O(n^{-5/2})$。若 $n$ 为奇数，$b_n$ 的两个贡献用同一个精确系数相减，完全抵消。只剩 $c_n$ 的首项 $3n^{-5/2}/(4\sqrt\pi)$，误差是 $O(n^{-7/2})$。若在相加前就把两个 $b_n$ 各自换成只带 $O(n^{-5/2})$ 误差的首项，奇数子序列的真正首项会被淹没在误差中。

## 习题

[查看本章题解](SOLUTIONS.md#第五十二章)

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 设 $F(z)=(1+2z)(1-3z)^{-3/2}$。验证单点传递的解析域，求系数首项及 $O(3^n n^{-1/2})$ 的加法余项。指出展开 $1+2z$ 后哪一项可以直接并入余项。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 对 $n\ge2$ 求 $[z^n](1-z)\operatorname{Log}(1-z)$ 的精确值。再给出 $[z^n](1-z)^{1/2}\operatorname{Log}(1-z)$ 的首项和加法余项，并说明两个首项为何有不同的对数因子。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 设 $F(z)=\sqrt{1-z}+(1-z)^2/(1+z)$，根号取原点处为 $1$ 的分支。用 $z=1$ 附近的展开解释误套单点传递会给出什么首项。再找出真正的首层系数及误差，说明哪条域假设失败。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 在 $|z|<1$ 中定义 $F(z)=-\operatorname{Log}(1-z^3)+\sqrt{1-z}$。将对数拆成三个径向带缺口的模型，说明为何分解出的是同一个原点分支，并分别求 $3\mid n$ 与 $3\nmid n$ 时的系数首项及加法余项。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 设 $F(z)=\sqrt{1-z}+2\sqrt{1+z}+z^4$。在 $\rho_+=1,\rho_-=-1$ 处分别取平方根模型，令 $\beta_+=\beta_-=2$。写出定理 52.5 中两处的 $B_j$ 以及必须匹配的函数值和导数值，求出所需的次数低于 $4$ 的 Hermite 插值多项式。检验减去两模型和该多项式后的余项。

</div>
