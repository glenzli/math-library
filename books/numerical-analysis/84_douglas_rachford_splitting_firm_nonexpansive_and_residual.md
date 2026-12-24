# 第八十四章 Douglas–Rachford 分裂：反射近端算子与残差收敛

原对偶混合梯度通过选择一个含交叉项的度量解鞍点问题。另一种处理两个非光滑凸函数的基本方法是 Douglas–Rachford 分裂：对每个函数各自作近端更新，再用反射算子的平均构造出有稳定固定点迭代的映射。这里的固定点变量通常不是原问题的最优点，真正的解由它的一次近端映射产生。本章证明反射非扩张性、固定点与最优性之间的对应、残差的非平均化收敛率，以及一个强凸光滑情况下的线性收敛保证。

## 84.1 近端映射、反射与平均

设有限维欧氏空间 $X$，$g,h$ 为真、下半连续凸函数。考虑 $\min_x(g(x)+h(x))$，并假设存在 $x_*$ 以及 $a_*\in\partial g(x_*)$、$-a_*\in\partial h(x_*)$；这是保证可分裂最优性条件的假设。注意普通最优点若缺少次梯度和法则的条件，不能自动拥有这样的分解。

固定步长 $\tau>0$，记 $J_g=\operatorname{prox}_{\tau g}$、$J_h=\operatorname{prox}_{\tau h}$。若 $x=J_g(u)$，$x'=J_g(v)$，由近端最优性 $(u-x)/\tau\in\partial g(x)$ 与单调性，

$$
\|x-x'\|^2\le\langle x-x',u-v\rangle.
$$

这是坚定非扩张（firmly nonexpansive）性质。特别 $J_g$ 非扩张；反射映射 $R_g=2J_g-I$ 也非扩张，因为

$$
\|R_g u-R_g v\|^2
=\|u-v\|^2+4\|x-x'\|^2-4\langle x-x',u-v\rangle
\le\|u-v\|^2.
$$

对 $h$ 同理。定义 Douglas–Rachford 映射

$$
T=\tfrac12(I+R_hR_g).
$$

因 $R_hR_g$ 非扩张，其与恒等映射的平均满足

$$
\|Tu-Tv\|^2+\|(I-T)u-(I-T)v\|^2\le\|u-v\|^2.
$$

这由平行四边形恒等式直接得到。具体更新为

$$
x^k=J_g(u^k),\qquad y^k=J_h(2x^k-u^k),\qquad
u^{k+1}=u^k+y^k-x^k=Tu^k.
$$

## 84.2 固定点与影子解

若 $u=Tu$，令 $x=J_g(u)$，$y=J_h(2x-u)$，则 $y=x$。近端最优性给

$$
a=(u-x)/\tau\in\partial g(x),\qquad
b=(2x-u-y)/\tau\in\partial h(y).
$$

由于 $y=x$，有 $a+b=0$。两条凸支持不等式相加证明 $x$ 是 $g+h$ 的全局最小点，并具有所需的次梯度分解。反向若 $a\in\partial g(x),-a\in\partial h(x)$，令 $u=x+\tau a$，则 $J_g(u)=x$ 且 $J_h(2x-u)=x$，故 $u$ 固定。因此固定点集合非空，而其近端像由具有分解证书的最优点组成。称 $x^k$ 为影子迭代，$u^k$ 称为固定点迭代；通常 $u_*\ne x_*$。

## 84.3 一般凸情形的收敛及残差

固定任一 $u_*\in\operatorname{Fix}T$，由坚定非扩张性，

$$
\|u^{k+1}-u_*\|^2+\|u^{k+1}-u^k\|^2\le\|u^k-u_*\|^2.
$$

于是序列有界、步差平方可求和、步差趋零。有限维取聚点 $\bar u$，由 $T$ 连续及步差趋零，$\bar u=T\bar u$。以该点为新的固定点使用距离非增性，得全序列 $u^k\to\bar u$。又 $J_g,J_h$ 连续，且 $\bar u$ 固定，所以 $x^k,y^k\to J_g(\bar u)$，即最优解。

残差 $\rho_k=\|u^{k+1}-u^k\|=\|y^k-x^k\|$ 非增，因为 $T$ 非扩张使 $\rho_{k+1}\le\rho_k$。累加距离不等式可得

$$
\sum_{k=0}^{N-1}\rho_k^2\le\|u^0-u_*\|^2,\qquad
\rho_{N-1}\le\|u^0-u_*\|/\sqrt N.
$$

这给出最后残差的 $O(N^{-1/2})$ 上界，而不仅是平均残差。同时对每一步，实际近端计算提供分裂证书

$$
a^k=(u^k-x^k)/\tau\in\partial g(x^k),\quad
b^k=(2x^k-u^k-y^k)/\tau\in\partial h(y^k),\quad
a^k+b^k=(x^k-y^k)/\tau.
$$

因此一致性残差 $\|x^k-y^k\|$ 与分裂平衡残差 $\|a^k+b^k\|$ 同时受控。然而 $a^k,b^k$ 分属不同点的次梯度，不能不加额外条件就把它们相加称为 $x^k$ 处普通目标次梯度，也不能直接从一致性残差宣称目标误差率。

## 84.4 一方强凸光滑时的线性率

进一步假设 $g$ 全空间可微，$\mu$-强凸且 $\nabla g$ 为 $L$-Lipschitz，其中 $L\ge\mu>0$。取 $x=J_g(u),x'=J_g(v)$，$a=\nabla g(x),a'=\nabla g(x')$。有 $u-v=x-x'+\tau(a-a')$，且 $R_g u-R_g v=x-x'-\tau(a-a')$。于是

$$
\begin{aligned}
\|R_g u-R_g v\|^2
&=\|u-v\|^2-4\tau\langle x-x',a-a'\rangle\\
&\le\|u-v\|^2-4\tau\mu\|x-x'\|^2.
\end{aligned}
$$

又 $\|u-v\|\le(1+\tau L)\|x-x'\|$，所以

$$
\|R_g u-R_g v\|\le q\|u-v\|,
\qquad q=\sqrt{1-\frac{4\tau\mu}{(1+\tau L)^2}}<1.
$$

根号非负，因为 $\mu\le L$ 且 $4\tau L/(1+\tau L)^2\le1$。$R_h$ 非扩张，故 $R_hR_g$ 为 $q$-压缩；$T$ 的压缩模至多 $(1+q)/2$。从 Banach 压缩原理，固定点唯一且

$$
\|u^k-u_*\|\le\left(\frac{1+q}{2}\right)^k\|u^0-u_*\|.
$$

影子迭代的距离也有相同上界，因为 $J_g$ 非扩张。取 $\tau=1/L$ 可使上式的 $q$ 界成为 $\sqrt{1-\mu/L}$。这是已证明的线性率充分界，并不宣称对任意具体函数和步长均最优。

## 84.5 习题

<div data-mb-exercise="ch84-ex01">

证明近端映射的坚定非扩张性和反射映射的非扩张性，再推出平均映射 $T$ 的坚定非扩张不等式。

</div>

<div data-mb-exercise="ch84-ex02">

设 $g=\mathbf1_C,h=\mathbf1_D$ 为非空闭凸集的指示函数（集内零、集外正无穷），$C\cap D\ne\emptyset$。证明 Douglas–Rachford 影子迭代收敛到一个交点，并写出其固定点对应关系。

</div>

<div data-mb-exercise="ch84-ex03">

严格证明 $\rho_k$ 非增和最后残差的 $O(N^{-1/2})$ 界。指出为什么仅由平方可求和不能直接得到该逐点速率。

</div>

<div data-mb-exercise="ch84-ex04">

取标量 $g(x)=(x-a)^2/2$、$h(x)=(x-b)^2/2$，$\tau=1$。计算两个反射算子、$T$ 的固定点和影子解，验证其线性收敛因子。

</div>

<div data-mb-exercise="ch84-ex05">

从强凸单调性和梯度 Lipschitz 性推导反射压缩因子 $q$，说明在该上界意义下最优步长是 $\tau=1/L$。若 $\mu=L$，解释所得平均映射压缩因子为何至多 $1/2$。

</div>

[本章习题解答](SOLUTIONS.md#第八十四章)
