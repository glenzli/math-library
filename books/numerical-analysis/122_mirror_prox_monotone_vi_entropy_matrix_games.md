# 第一百二十二章 非欧氏 Mirror–Prox 的单调变分不等式与熵博弈算法

上一章的镜像下降对一般凸函数有 $O(K^{-1/2})$ 误差。在凸凹鞍点、单调变分不等式中，即使算子连续光滑，也未必是凸势函数的梯度；单步镜像下降的收敛分析不能直接套用梯度光滑下降。Mirror–Prox 在同一个 Bregman 几何中先作预测，再用预测点的算子值修正，给出光滑单调问题的 $O(K^{-1})$ 证书。本章证明该一般结论，并特化到有限零和矩阵博弈。

## 122.1 单调算子与弱间隙函数

设 $Q$ 非空闭凸，$F:Q\to E^*$ 连续，满足单调性

$$
\langle F(x)-F(y),x-y\rangle\ge0\quad(x,y\in Q),
$$

且相对于选定范数 $\|\cdot\|$ 及对偶范数 $\|\cdot\|_*$，存在 $L>0$ 使 $\|F(x)-F(y)\|_*\le L\|x-y\|$。变分不等式要求找 $x_*\in Q$ 使

$$
\langle F(x_*),u-x_*\rangle\ge0\quad\forall u\in Q.
$$

为评价近似解，取弱间隙函数

$$
\operatorname{Gap}(z)=\sup_{u\in Q}\langle F(u),z-u\rangle .
$$

它非负，因为可取 $u=z$；若 $z$ 为变分不等式解，单调性给 $\langle F(u),z-u\rangle\le\langle F(z),z-u\rangle\le0$，故间隙零。反向若间隙零，对任意 $w\in Q$ 取 $u_t=z+t(w-z)$、$t\in(0,1]$，有 $-t\langle F(u_t),w-z\rangle\le0$。除以 $t$ 并令 $t\downarrow0$，由连续性得 $\langle F(z),w-z\rangle\ge0$，故 $z$ 确是解。这给弱间隙零与求解的充要关系。若 $Q$ 无界，间隙可能无穷；下面定量证明要求比较点初始散度有统一界，或只研究有界比较子集。

## 122.2 同基点的预测与修正

沿用上一章的一强凸距离生成函数 $\omega$、散度 $D$ 以及镜像映射 $P_x(\eta g)$，假设各实际基点和镜像解处可微。一步 Mirror–Prox 为

$$
y_k=P_{x_k}(\eta F(x_k)),\qquad
x_{k+1}=P_{x_k}(\eta F(y_k)).
$$

两个镜像子问题必须从同一个 $x_k$ 为基点。若第二步改用 $y_k$ 为基点，则不再是本章分析的算法，三点恒等式消项也会改变。

固定任意比较点 $u$，上一章三点不等式用于修正步给

$$
\eta\langle F(y_k),x_{k+1}-u\rangle
\le D(u,x_k)-D(u,x_{k+1})-D(x_{k+1},x_k).
$$

用于预测步，则取比较点 $x_{k+1}$ 得

$$
\eta\langle F(x_k),y_k-x_{k+1}\rangle
\le D(x_{k+1},x_k)-D(x_{k+1},y_k)-D(y_k,x_k).
$$

两式相加并修正算子取值点，得到精确的单步上界

$$
\begin{aligned}
\eta\langle F(y_k),y_k-u\rangle
&\le D(u,x_k)-D(u,x_{k+1})\\
&\quad-D(x_{k+1},y_k)-D(y_k,x_k)\\
&\quad+\eta\langle F(y_k)-F(x_k),y_k-x_{k+1}\rangle.
\end{aligned}
$$

由 Lipschitz 与对偶范数，

$$
\eta\langle F(y_k)-F(x_k),y_k-x_{k+1}\rangle
\le\frac{\eta L}{2}(\|y_k-x_k\|^2+\|y_k-x_{k+1}\|^2).
$$

当 $0<\eta\le1/L$，一强凸给两个负散度至少抵消上述项。因此

$$
\boxed{\eta\langle F(y_k),y_k-u\rangle
\le D(u,x_k)-D(u,x_{k+1}).}
$$

若 $\eta L<1$，还可保留额外的负项 $-(1-\eta L)(\|y_k-x_k\|^2+\|y_k-x_{k+1}\|^2)/2$，有助于残差分析。本章不把它过度解释为一般问题的末迭代间隙收敛率。

## 122.3 平均间隙的 $O(1/K)$ 界

对 $k=0,\ldots,K-1$ 求和，得到比弱间隙更直接的在线比较式

$$
\frac1K\sum_k\langle F(y_k),y_k-u\rangle
\le\frac{D(u,x_0)}{\eta K}.
$$

由单调性，$\langle F(u),y_k-u\rangle\le\langle F(y_k),y_k-u\rangle$。令预测点的均值 $\bar y_K=K^{-1}\sum_k y_k\in Q$，则

$$
\langle F(u),\bar y_K-u\rangle\le\frac{D(u,x_0)}{\eta K}.
$$

若 $R^2=\sup_{u\in Q}D(u,x_0)<\infty$，取全体比较点上确界，从而

$$
\operatorname{Gap}(\bar y_K)\le R^2/(\eta K).
$$

选最大允许步长 $\eta=1/L$，得到 $LR^2/K$。若每步步长 $\eta_k$ 可变但仍满足 $\eta_k L\le1$，相同计算给加权均值 $\bar y=(\sum\eta_k y_k)/(\sum\eta_k)$ 的间隙不超过 $R^2/\sum\eta_k$，因为单步左边本来带步长而右侧直接望远镜消项。这里没有声称在没有额外假设时最后一个 $x_K$ 或 $y_K$ 也有同一间隙率。

与第87章欧氏外梯度方法相比，若取 $\omega(x)=\|x\|_2^2/2$，镜像映射就是欧氏投影子问题，$D(u,x)=\|u-x\|_2^2/2$，故算法和估计恢复欧氏外梯度的形式。Mirror–Prox 将这个结果扩展到匹配约束集几何的非欧氏范数。

## 122.4 矩阵零和博弈的单调表示

设 $A$ 为 $d\times m$ 实矩阵，$p\in\Delta_d$ 为最小化者、$q\in\Delta_m$ 为最大化者，双线性支付 $\Phi(p,q)=p^\mathsf T A q$。令 $z=(p,q)$，定义

$$
F(z)=(Aq,-A^\mathsf T p).
$$

这是相对于 $z$ 的斜对称线性算子。对差值 $(\Delta p,\Delta q)$，

$$
\langle F(z)-F(z'),z-z'\rangle
=\Delta p^\mathsf TA\Delta q-\Delta q^\mathsf TA^\mathsf T\Delta p=0,
$$

所以满足单调性。取乘积范数

$$
\|(h,k)\|=(\|h\|_1^2+\|k\|_1^2)^{1/2},
\qquad
\|(a,b)\|_*=(\|a\|_\infty^2+\|b\|_\infty^2)^{1/2}.
$$

后者为其对偶范数，因为先对两部分各自使用 $\ell^1$ 对偶界、再对两个标量用欧氏 Cauchy–Schwarz，且可通过在各部分最大坐标上集中向量实现等号。令 $M=\max_{ij}|A_{ij}|$，矩阵乘法给 $\|A\Delta q\|_\infty\le M\|\Delta q\|_1$、$\|A^\mathsf T\Delta p\|_\infty\le M\|\Delta p\|_1$，故 $F$ 的 Lipschitz 常数可取 $L=M$。若 $M=0$，支付恒零、任意点都是解，以下取 $M>0$。

取两个单纯形的负熵之和为 $\omega$，散度为两个 KL 散度之和。由于分别关于 $\ell^1$ 一强凸，和散度至少为 $\tfrac12(\|\Delta p\|_1^2+\|\Delta q\|_1^2)$，正是上述乘积范数的要求。取均匀正初值，$R^2\le\log d+\log m$（若任一维等于一，其单纯形为单点、熵贡献零）。每个镜像步骤都可分别用乘法权重公式计算。

## 122.5 显式预测修正与鞍点证书

记当前基点为 $(p_k,q_k)$、预测点为 $(\widetilde p_k,\widetilde q_k)$。预测步骤为

$$
\widetilde p_{k,i}=
\frac{p_{k,i}e^{-\eta(Aq_k)_i}}
{\sum_l p_{k,l}e^{-\eta(Aq_k)_l}},\qquad
\widetilde q_{k,j}=
\frac{q_{k,j}e^{+\eta(A^\mathsf T p_k)_j}}
{\sum_l q_{k,l}e^{+\eta(A^\mathsf T p_k)_l}} .
$$

修正步骤为

$$
p_{k+1,i}=
\frac{p_{k,i}e^{-\eta(A\widetilde q_k)_i}}
{\sum_l p_{k,l}e^{-\eta(A\widetilde q_k)_l}},\qquad
q_{k+1,j}=
\frac{q_{k,j}e^{+\eta(A^\mathsf T\widetilde p_k)_j}}
{\sum_l q_{k,l}e^{+\eta(A^\mathsf T\widetilde p_k)_l}} .
$$

注意修正公式前面的因子仍然是 $p_{k,i},q_{k,j}$，不是预测概率。所有坐标保持正，因此负熵的不可微边界不妨碍迭代。

对比较点 $(p,q)$ 与任意 $(\bar p,\bar q)$，直接展开弱间隙的内积，

$$
\langle F(p,q),(\bar p-p,\bar q-q)\rangle
=\bar p^\mathsf T A q-p^\mathsf T A\bar q.
$$

故弱间隙等于鞍点支付间隙

$$
\operatorname{Gap}(\bar p,\bar q)=
\max_{q\in\Delta_m}\bar p^\mathsf T A q
-\min_{p\in\Delta_d}p^\mathsf T A\bar q.
$$

由线性函数在单纯形上的极值可在顶点取到，它可直接计算为 $\max_j(A^\mathsf T\bar p)_j-\min_i(A\bar q)_i$。因此对预测概率的平均 $(\bar p_K,\bar q_K)$、步长 $\eta=1/M$，有可验证的误差证书

$$
\boxed{
\max_j(A^\mathsf T\bar p_K)_j-\min_i(A\bar q_K)_i
\le\frac{M(\log d+\log m)}K.
}
$$

该界以对数依赖维数，只需支付矩阵的绝对值界，而不需估计欧氏谱范数或求逆。支付间隙为零时，两个策略组成鞍点，因为 $\bar p^\mathsf T A\bar q$ 总位于上下极值之间；若间隙至多 $\varepsilon$，双方任一单边改变策略最多可改善 $\varepsilon$。这给出实际可用于停止算法的证书，而不仅是理论迭代数界。

## 习题

<div data-mb-exercise="ch122-ex01">

证明弱间隙非负，且在连续单调算子下弱间隙为零等价于原变分不等式。

</div>

<div data-mb-exercise="ch122-ex02">

对 Mirror–Prox 的预测和修正分别应用三点不等式，推导精确单步估计并说明步长限制及保留负余项的来源。

</div>

<div data-mb-exercise="ch122-ex03">

由单步估计证明预测点平均的弱间隙界；若每步步长变化，恢复相应的加权平均形式。

</div>

<div data-mb-exercise="ch122-ex04">

证明零和矩阵博弈的算子 $F$ 单调，并在上述乘积范数下 Lipschitz 常数可取最大矩阵元素绝对值；验证熵散度的一强凸性。

</div>

<div data-mb-exercise="ch122-ex05">

写出矩阵博弈的预测与修正乘法权重公式，推导可计算支付间隙及 $O((\log d+\log m)/K)$ 证书。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
