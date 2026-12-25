# 第四百四十九章　Friedgut junta 近似与 Fourier 截断：总影响力很小时能否只观察少数坐标来做出决定？

对于一个含有成千上万输入坐标的布尔函数，总影响力大小衡量随机挑选一位并翻转时对输出的总体敏感程度。如果总影响力很小，函数可能仍然真正依赖很多坐标，只是某些坐标仅在极少数输入上发挥作用。我们因此不应期望把所有小影响坐标完全消去而保持函数处处不变，更合理的目标是：在均匀随机输入下，以高概率正确地重建函数，而且重建只需要一小部分输入坐标。本章将证明 Friedgut 的 junta 近似定理的一种显式形式，证明结合高次数 Fourier 截断、超收缩及条件期望，然后讨论这种近似与精确依赖之间的区别。

## 449.1 只依赖少数坐标的函数与投影

令 $\Omega=\{-1,1\}^m$ 带均匀概率，$f:\Omega\to\{-1,1\}$。如果存在集合 $J\subseteq[m]$，使对于所有在 $J$ 上取值相同的 $x,y$ 有 $f(x)=f(y)$，则说 $f$ 仅依赖 $J$ 中的坐标。一个最多依赖 $k$ 个坐标的布尔函数称为 $k$-junta（小坐标函数）；此处 $k=0$ 允许常数函数。

对于任意给定 $J$，定义条件均值

$$
 g_J(x)=\mathbb E[f(X)\mid X_J=x_J].
$$

它是只依赖 $J$ 的实函数，一般在区间 $[-1,1]$ 内，并不一定自身就是布尔函数。从条件期望的偏差正交性，对于任意只依赖 $J$ 的实函数 $\varphi$，

$$
 \mathbb E[(f-\varphi)^2]
 =\mathbb E[(f-g_J)^2]+\mathbb E[(g_J-\varphi)^2].
 \tag{449.1}
$$

证明是打开展开平方后，交叉项含 $\mathbb E[f-g_J\mid X_J]=0$，因而消失。这说明条件均值是这一组坐标所能提供的最佳平方误差近似。

将 $f$ 展开为 Fourier 字符，条件于 $X_J$ 后，只要 $S\not\subseteq J$，字符 $\chi_S$ 含有至少一个未给定的均匀独立坐标，故其条件期望为零；若 $S\subseteq J$ 则字符已完全确定。因此

$$
 g_J(x)=\sum_{S\subseteq J}\widehat f(S)\chi_S(x),\qquad
 \|f-g_J\|_2^2=\sum_{S\not\subseteq J}\widehat f(S)^2.
 \tag{449.2}
$$

此处的近似与“保留所有次数不超过某个数的 Fourier 项”不同：$J$ 中可以出现任意次数，但不允许其他坐标出现。若要得到小坐标近似，必须具体控制包含小影响坐标的谱质量。

## 449.2 把实值投影变成布尔近似

令 $h_J(x)=\operatorname{sgn}(g_J(x))$，其中 $\operatorname{sgn}$ 取值 $\pm1$，在零点约定为 $+1$。它仍只依赖 $J$，而且是布尔函数。若 $h_J(x)\ne f(x)$，则 $f(x)$ 与 $g_J(x)$ 异号或 $g_J(x)=0$，因此 $|f(x)-g_J(x)|\ge1$。所以

$$
 \Pr(f(X)\ne h_J(X))\le\|f-g_J\|_2^2.
 \tag{449.3}
$$

更准确地说，条件于 $X_J$ 后，布尔输出 $f$ 取 $+1$ 的概率是 $(1+g_J)/2$，取 $-1$ 的概率是 $(1-g_J)/2$。最佳只使用这些坐标的布尔选择就是取概率较大的符号，因此

$$
 \Pr(f\ne h_J)=\tfrac12\mathbb E(1-|g_J|).
 \tag{449.4}
$$

而 $\|f-g_J\|_2^2=1-\mathbb E g_J^2$（由式 (449.1) 或条件求期望）。利用 $1-|g_J|\le1-g_J^2$，甚至可得 $\Pr(f\ne h_J)\le\frac12\|f-g_J\|_2^2$。下文使用较简单的式 (449.3) 已足够。

一个近似函数的误差是按均匀输入计算的；若只在一个很小的输入族中发生差错，对于这种指标可以接受，但对于要求处处相等的恒等式则不能忽略。因此 junta 近似是分布意义下的结构结论。

## 449.3 低阶谱在大影响坐标上集中

定义第 $i$ 个坐标影响力 $I_i=\Pr(f(X)\ne f(X^{(i)}))$，总影响力 $I=\sum_iI_i$。由第 446.1 节，

$$
 I_i=\sum_{S\ni i}\widehat f(S)^2,\qquad
 I=\sum_S|S|\widehat f(S)^2.
$$

取参数 $\theta>0$，令 $J=\{i:I_i\ge\theta\}$，则 $|J|\theta\le I$，即 $|J|\le I/\theta$。我们要估计式 (449.2) 右端只含至少一个不在 $J$ 的坐标的 Fourier 质量。

取非负整数 $k$。对 $S\not\subseteq J$ 且 $|S|\le k$，至少有一个 $i\in S\setminus J$，故

$$
 \sum_{\substack{|S|\le k\\S\not\subseteq J}}\widehat f(S)^2
 \le \sum_{i\notin J}\sum_{\substack{S\ni i\\|S|\le k}}\widehat f(S)^2.
$$

由式 (446.2) 取 $\rho=1/\sqrt3$，每个 $i$ 的带权和满足
$\sum_{S\ni i}3^{-|S|}\widehat f(S)^2\le I_i^{3/2}$。对低阶 $|S|\le k$ 乘 $3^k$ 可去权，于是

$$
 \sum_{\substack{|S|\le k\\S\not\subseteq J}}\widehat f(S)^2
 \le 3^k\sum_{i\notin J}I_i^{3/2}
 \le3^k\sqrt\theta\,I.
 \tag{449.5}
$$

高阶部分则无需检查坐标，因为

$$
 \sum_{|S|>k}\widehat f(S)^2
 \le\frac1{k+1}\sum_{|S|>k}|S|\widehat f(S)^2\le\frac I{k+1}.
 \tag{449.6}
$$

式 (449.5) 与 (449.6) 合并，得到

$$
 \boxed{\ \|f-g_J\|_2^2\le
 3^k\sqrt\theta\,I+\frac I{k+1}.\ }
 \tag{449.7}
$$

其中第一项控制低阶谱漏掉的坐标，第二项控制所有高阶谱。这个结果的关键是超收缩增强了小影响的幂：如果仅用 Parseval 给每个漏掉坐标的质量 $\le I_i$，就无法从总影响力界推出有用的少坐标近似。

## 449.4 Friedgut 小总影响近似定理

**定理。** 给 $0<\varepsilon<1$ 和布尔函数 $f$，总影响力 $I=I(f)$。若 $I\le\varepsilon$，则存在常数布尔函数 $h$ 满足 $\Pr(f\ne h)\le\varepsilon$。若 $I>\varepsilon$，则存在布尔函数 $h$ 只依赖某个集合 $J$ 的坐标，满足

$$
 \Pr(f\ne h)\le\varepsilon,\qquad
 |J|\le \min\!\left(m,\ \frac{4I^3}{\varepsilon^2}
            9^{\lceil 2I/\varepsilon\rceil}\right).
 \tag{449.8}
$$

特别地，所需坐标数存在只依赖 $I,\varepsilon$ 而不依赖环境维数 $m$ 的上界。

**证明。** 若 $I\le\varepsilon$，选择空集 $J$，条件均值是常数 $\mathbb Ef$，由式 (449.2) 及 Poincaré 关系，$\|f-g_\varnothing\|_2^2=\operatorname{Var}f\le I\le\varepsilon$。由式 (449.3)，符号选择给所需常数函数。

若 $I>\varepsilon$，令

$$
 k=\lceil2I/\varepsilon\rceil,\qquad
 \theta=\left(\frac{\varepsilon}{2I3^k}\right)^2.
$$

这使 $\theta\in(0,1)$，因为 $\varepsilon/(2I)<1/2$。按第 449.3 节取 $J=\{i:I_i\ge\theta\}$。则

$$
 3^k\sqrt\theta\,I=\varepsilon/2,\qquad
 \frac I{k+1}<\varepsilon/2.
$$

式 (449.7) 给 $\|f-g_J\|_2^2\le\varepsilon$，再用式 (449.3) 把 $g_J$ 取符号得到布尔近似 $h_J$。而 $|J|\le I/\theta=4 I^3 9^k/\varepsilon^2$，且必然 $|J|\le m$。这就是式 (449.8)。证毕。

这个显式界经常写成 $\exp(O(I/\varepsilon))$：当 $I>\varepsilon$ 时，令 $u=I/\varepsilon>1$，则 $4I^3/\varepsilon^2=4\varepsilon u^3\le4u^3\le e^{Cu}$（某个绝对常数 $C$），且 $k\le2u+1$。所以除了环境维数这一平凡上界外，定理保证用规模为 $e^{O(I/\varepsilon)}$ 的坐标集合就能完成近似。这里没有声称指数中的常数最优。

## 449.5 小总影响与对称函数的限制

取一个非恒定布尔函数，其全局均值 $\mathbb Ef$ 接近零、方差显著。若它同时具有坐标传递对称性，则所有影响力相同，$\max I_i=I/m$。由式 (446.5)，$I\ge(\operatorname{Var}f)\log m/12$。所以当维数增大且方差保持正下界时，总影响力必定趋于无穷，不可能一直保持固定常数。

这种观察与 junta 定理的结论一致：一个真正受巨大数量地位对称坐标共同决定的非平凡输出，通常不能以任意小误差只观察一个固定坐标数的集合而忽略剩下所有坐标。如果要将这一点严格写成近似不可能性，还可以使用傅里叶分解。例如令函数具有坐标传递对称性，所有影响力为 $\delta$。对任意 $J$，由每个非空 $S\subseteq J$ 至少贡献一个 $I_i$ 的谱求和，

$$
 \operatorname{Var}(g_J)=\sum_{\varnothing\ne S\subseteq J}\widehat f(S)^2
 \le\sum_{i\in J}I_i=|J|\delta.
 \tag{449.9}
$$

因而 $\|f-g_J\|_2^2=\operatorname{Var}f-\operatorname{Var}g_J\ge\operatorname{Var}f-|J|\delta$。对于任意只依赖 $J$ 的布尔函数 $h$，由式 (449.1) 与 $|f-h|^2=4\mathbf1_{\{f\ne h\}}$，

$$
 \Pr(f\ne h)\ge\tfrac14(\operatorname{Var}f-|J|\delta).
$$

在方差显著、单点影响很小时，固定坐标集合无法以过低误差预测函数。这是平方误差投影结构直接给出的限制，而不是额外的理想化独立性假设。

## 449.6 精确依赖与可近似依赖

构造如下布尔函数：规定一部分输入坐标是地址，另一部分是数据；输出等于按地址指定的数据位。设地址由 $k$ 个比特构成，数据共有 $2^k$ 位，因此总维数 $m=k+2^k$。数据位 $j$ 只有在地址选中它时才关键，故每个数据位影响力为 $2^{-k}$，总数据影响为一。每个地址位的翻转将指向另一不同数据位；两个独立均匀数据符号不同的概率为一半，所以每个地址位影响力为 $1/2$，总地址影响为 $k/2$。于是

$$
 I=1+k/2.
$$

然而它精确依赖所有数据位及所有地址位。这个例子中总影响力只随 $k$ 而非环境维数 $2^k$ 线性增长，说明“小影响力数据位很多”这一现象真实存在。若只允许查看固定的 $J$ 个坐标，包含的全部数据位数为 $d\le|J|$。条件于完整地址以及已观察的数据位，若指定数据位不在观察集合中，其值仍独立均匀，因此任何只观察 $J$ 的方法在这类输入上错误概率至少一半；故误差至少 $(1-d/2^k)/2$。若要求误差小于固定 $\varepsilon<1/2$，必有 $d\ge(1-2\varepsilon)2^k$。所以对这组函数，近似所需坐标数随总影响力 $I$ 指数级增长是可能的。定理的指数依赖并不仅来自上界证明过于粗糙。

## 习题

<div data-mb-exercise="ch449-ex01">

在三维布尔立方体上取 $f(x)=x_1x_3$。对于 $J=\{1,2\}$ 和 $J=\{1,3\}$，分别计算条件均值投影 $g_J$、平方误差以及符号近似的错误概率。

</div>

<div data-mb-exercise="ch449-ex02">

假设某布尔函数的总影响力 $I=2$，希望以错误概率至多 $\varepsilon=1/2$ 的方式进行 junta 近似。使用第 449.4 节的明确参数 $k,\theta$ 和坐标数界给出数值表达（不要求将大整数完全展开）。

</div>

<div data-mb-exercise="ch449-ex03">

证明若某布尔函数的总影响力 $I<1/10$，那么存在常数布尔函数与它在至少 $95\%$ 的均匀输入上相同。使用式 (449.4) 的精细误差界。

</div>

<div data-mb-exercise="ch449-ex04">

设函数 $f$ 具有坐标传递对称性，方差为 $3/4$，每个坐标影响力为 $1/100$。证明任何仅观察不超过 20 个坐标的布尔近似，其错误概率至少为 $11/80$。

</div>

<div data-mb-exercise="ch449-ex05">

对第 449.6 节的地址函数取 $k=3$（八个数据位），求总影响力。若希望一个只观察预定坐标集合的布尔近似错误概率不超过 $1/8$，证明它至少要观察六个数据位。

</div>
