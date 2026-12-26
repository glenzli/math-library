# 第三十二章　重心插值为什么可以只计算一个商，权重近似又如何影响结果和误差证书

上一章求出了从样本数据到整个区间的准确放大因子，但直接展开多个 Lagrange 多项式再相加，并不是唯一的求值方式。重心公式通过一个有理式的分子和分母计算原本的多项式插值，所有数据是线性进入分子的。然而权重一旦有误，该有理式一般不再等于准确插值多项式，甚至可能出现人为的分母接近零。本章证明重心公式的严格等价、Chebyshev–Lobatto 节点的简单权重，并给同时处理数据误差和权重误差的明确充分条件。

## 32.1　从节点因子推导两种重心形式

沿用上一章的互异实节点 $x_0,\ldots,x_N$，定义首一节点多项式
$$
 \omega(x)=\prod_{i=0}^N(x-x_i).
$$
其每个根均单重，故 $\omega'(x_j)=\prod_{i\ne j}(x_j-x_i)\ne0$。称
$$
 \lambda_j=\frac1{\omega'(x_j)}
 \tag{32.1}
$$
为准确重心权重（这些权重可为负，与求积权重不是同一概念）。由 Lagrange 基直接得到，在 $x$ 不等于任何节点时，
$$
 \ell_j(x)=\frac{\lambda_j\omega(x)}{x-x_j},\qquad
 p(x)=\omega(x)\sum_j\frac{\lambda_jy_j}{x-x_j}.
 \tag{32.2}
$$
第二式常称第一重心公式。由于 $\sum_j\ell_j(x)=1$，有
$$
 \omega(x)\sum_{j=0}^N\frac{\lambda_j}{x-x_j}=1.
$$
在非节点上 $\omega(x)\ne0$，所以准确的分母和始终非零。消去 $\omega$，得到

**命题 32.1（第二重心公式）。** 对任意非节点 $x$，
$$
 p(x)=
  \frac{\displaystyle\sum_{j=0}^N\lambda_j y_j/(x-x_j)}
       {\displaystyle\sum_{j=0}^N\lambda_j/(x-x_j)}.
 \tag{32.3}
$$
当 $x=x_i$，定义输出为 $y_i$，从连续性看这也是有理表达式的可去极限。所有权重共同乘一个非零实常数不会改变 (32.3)。

**证明。** 非节点情形已由 (32.2) 与上述分母恒等式推出。若 $x\to x_i$，将分子和分母同时乘 $(x-x_i)$，其他项均趋零，极限为 $\lambda_i y_i/\lambda_i=y_i$。共同乘非零因子在商中消去。证毕。

重心公式具有数学上的精确等价性，但这还没有讨论浮点求和、点接近节点时的舍入以及近似权重问题。以下先在精确实数运算模型中控制标称权重与数据的不确定性。

## 32.2　Chebyshev–Lobatto 节点的简单重心权重

对 $x_j=\cos(j\pi/N)$，存在不需要计算许多节点差乘积的简洁权重形式。

**定理 32.2（Lobatto 权重）。** 对 $N\ge1$，在共同非零比例意义下，准确权重为
$$
 \lambda_j\ \propto\ (-1)^j c_j,\qquad
 c_j=\begin{cases}
 1/2,&j=0,N,\\
 1,&0<j<N .
 \end{cases}
 \tag{32.4}
$$

**证明。** 定义第二类 Chebyshev 多项式 $U_{N-1}$，在 $0<\theta<\pi$ 有
$U_{N-1}(\cos\theta)=\sin(N\theta)/\sin\theta$。
通过正弦加法公式可以得到递推 $U_{m+1}(x)=2xU_m(x)-U_{m-1}(x)$、$U_0=1,U_1=2x$，从而它确是次数 $N-1$、首项系数 $2^{N-1}$ 的多项式（$N=1$ 即 $U_0$）。其内点根正好是 $\cos(j\pi/N)$，$j=1,\ldots,N-1$，故首一节点多项式为
$$
 \omega(x)=2^{1-N}(x^2-1)U_{N-1}(x).
 \tag{32.5}
$$
对于内节点 $x_j=\cos\theta_j$，$U_{N-1}(x_j)=0$，且由角度导数和 $dx/d\theta=-\sin\theta$，
$$
 U_{N-1}'(x_j)
 =-\frac{N\cos(N\theta_j)}{\sin^2\theta_j}
 =-\frac{N(-1)^j}{\sin^2\theta_j}.
$$
所以 $\omega'(x_j)=2^{1-N}N(-1)^j$。在端点，由正弦比值极限 $U_{N-1}(1)=N$、$U_{N-1}(-1)=(-1)^{N-1}N$，得到
$\omega'(1)=2^{2-N}N$、$\omega'(-1)=2^{2-N}N(-1)^N$。对这些导数取倒数并消去共同因子 $2^{N-1}/N$，得到 (32.4)。证毕。

端点半权与内部全权不能随意统一，否则虽然仍能在节点处指定相同的插值值，但非节点的有理公式一般会偏离精确插值。若使用近似的改变权重，必须定量核验其误差。

## 32.3　权重的相对误差如何作用于分母

设准确权重 $\lambda_j$ 已选择任意共同非零比例。我们实际使用 $\widetilde\lambda_j$，假设存在同一个非零常数 $c$ 及各相对误差 $e_j$，使
$$
 \widetilde\lambda_j=c\lambda_j(1+e_j),
          \qquad |e_j|\le\eta,\quad j=0,\ldots,N .
 \tag{32.6}
$$
这里将共同尺度 $c$ 单独提取，是因为它不影响 (32.3)。我们关心的是不同权重之间的相对误差。对非节点 $x$，记
$$
 h(x)=\sum_{j=0}^N e_j\ell_j(x).
$$
由准确权重的归一化与 (32.2)，可以将扰动分母写成
$$
 \sum_j\frac{\widetilde\lambda_j}{x-x_j}
   =c\left(\sum_j\frac{\lambda_j}{x-x_j}\right)
                           [1+h(x)] .
 \tag{32.7}
$$
确实 $\ell_j(x)=[\lambda_j/(x-x_j)]/[\sum_k\lambda_k/(x-x_k)]$。因此
$$
 |h(x)|\le\eta\Lambda(x)\le\eta\Lambda_N.
$$

**定理 32.3（分母不引入实极点的充分证书）。** 若
$$
 \eta\Lambda_N<1,
 \tag{32.8}
$$
则扰动重心商的分母在整个区间的所有非节点处严格非零；在每个节点的奇点仍为可去的，且极限为该节点给定的数据。扰动权重对应的归一化系数
$$
 \widetilde\ell_j(x)=\frac{(1+e_j)\ell_j(x)}{1+h(x)}
 \tag{32.9}
$$
在全区间连续，满足 $\sum_j\widetilde\ell_j(x)=1$，以及
$$
 \sum_j|\widetilde\ell_j(x)|
 \le \frac{(1+\eta)\Lambda(x)}{1-\eta\Lambda(x)} .
 \tag{32.10}
$$

**证明。** 准确分母在非节点处非零，由 (32.7) 和 $|h(x)|\le\eta\Lambda_N<1$，扰动分母也非零。在节点 $x_i$，由 $\Lambda_N\ge1$ 与 (32.8) 得 $\eta<1$，从而 $\widetilde\lambda_i\ne0$；与命题32.1相同的乘 $(x-x_i)$ 取极限，得到该节点的数据。式 (32.9) 直接由 (32.7) 推得，并因分母 $1+h$ 在整个区间严格正而给连续延拓。再由 $\sum_j(1+e_j)\ell_j=1+h$，归一化总和为一。绝对值总和使用 $|1+e_j|\le1+\eta$ 以及 $|1+h|\ge1-\eta\Lambda(x)$ 得 (32.10)。证毕。

这是相对权重误差与 Lebesgue 常数相互作用的严格条件：不一定要逐个权重有极高的相对精度，但相对误差上界乘上节点配置的放大因子必须足够小。条件失败时只是失去这一保证，并不表示分母必然消失。

## 32.4　同时存在节点数据误差和权重误差

令精确给定的节点数据为 $y_j$，实际数据为 $\widetilde y_j=y_j+\xi_j$，假设 $|\xi_j|\le\delta$。准确插值多项式为 $p=\sum_j \ell_j y_j$，扰动公式输出为
$$
 \widetilde p(x)=\sum_j\widetilde\ell_j(x)\widetilde y_j.
$$
取任意常数 $m$，令 $R=\max_j|y_j-m|$。因为准确插值保常数，$|p(x)-m|\le R\Lambda(x)$，从而 $|y_j-p(x)|\le R(1+\Lambda(x))$。

**定理 32.4（同时扰动的统一误差证书）。** 在 (32.6)、(32.8) 下，
$$
 |\widetilde p(x)-p(x)|
 \le\frac{(1+\eta)\Lambda(x)\delta+
                  \eta R\Lambda(x)(1+\Lambda(x))}
             {1-\eta\Lambda(x)}
 \tag{32.11}
$$
对整个区间成立，故可用 $\Lambda_N$ 替代每个 $\Lambda(x)$ 得统一上界。

**证明。** 由 (32.9) 直接展开分子，
$$
 \begin{aligned}
 [1+h(x)](\widetilde p(x)-p(x))
  ={}&\sum_j(1+e_j)\ell_j(x)\xi_j\\
     &+\sum_j e_j\ell_j(x)[y_j-p(x)].
 \end{aligned}
$$
第一行绝对值至多 $(1+\eta)\Lambda(x)\delta$，第二行至多 $\eta\Lambda(x)R(1+\Lambda(x))$。再除以 $1+h(x)\ge1-\eta\Lambda(x)>0$，得到 (32.11)。节点上的结果已由连续性成立，亦可直接由 $\widetilde p(x_i)-p(x_i)=\xi_i$ 验证。对于统一上界，右侧分子关于非负 $\Lambda$ 非降、分母正且非增，故用 $\Lambda_N$ 代入有效。证毕。

若 $y$ 为常值并且 $\delta=0$，可取 $R=0$，(32.11) 给零误差，反映扰动表达仍然精确保常数。对于非恒定数据，可取 $m=(\min_j y_j+\max_j y_j)/2$，使 $R$ 为数据范围的一半；相较直接使用 $\max_j|y_j|$，这种平移不变的证书在数据整体偏大但振幅较小时可能很重要。

若原样本来自某连续函数 $f$，即 $y_j=f(x_j)$，在 (32.11) 右侧再加 (31.5) 的 $(1+\Lambda_N)E_N(f)$，即可控制 $\widetilde p-f$ 的全区间误差。若只知道实际数据而不知准确数据的范围，可用 $R\le \max_j|\widetilde y_j-m|+\delta$ 得保守的可计算值。

## 32.5　节点坐标不确定时的权重比例估计

上述重心误差证书假定准确和扰动商均使用相同节点坐标。若节点本身也被扰动，必须另外估计其影响，不能直接把 (32.11) 对号入座。一个有用的单独事实是：若 $\widehat x_j=x_j+\zeta_j$，$|\zeta_j|\le\epsilon$，记原节点最小间距 $\Delta=\min_{i\ne j}|x_i-x_j|$。若 $\tau=2\epsilon/\Delta<1$，则扰动节点仍互异，而且
$$
 \frac{\widehat\lambda_j}{\lambda_j}
   =\prod_{i\ne j}
      \left(1+\frac{\zeta_j-\zeta_i}{x_j-x_i}\right)^{-1},
 \qquad
 (1+\tau)^{-N}\le\frac{\widehat\lambda_j}{\lambda_j}
                  \le(1-\tau)^{-N}.
 \tag{32.12}
$$
其中 $\widehat\lambda_j=1/\prod_{i\ne j}(\widehat x_j-\widehat x_i)$ 为扰动后节点的准确首一重心权，原权也取首一规范 (32.1)。

证明：每一个节点差的相对变化绝对值不超过 $\tau$，所以它的乘法因子为严格正的 $[1-\tau,1+\tau]$ 中的数。逐因子取倒数并相乘，得公式与界。特别地若考虑在固定原节点处误用这些扰动权重的情况，就可以取 $\eta=(1-\tau)^{-N}-1$ 代入 (32.6)。理由是
$1-(1+\tau)^{-N}\le(1-\tau)^{-N}-1$，由 $t\mapsto t^{-N}$ 在 $t>0$ 凸，从 $1-\tau,1+\tau$ 的中点不等式得到。

但若求值公式同时使用扰动节点 $\widehat x_j$，它所表示的是另一个节点集合的插值。要认证它与原插值的差，必须处理基函数的节点移动，而不仅是权重乘法变化。另一方面，真正的浮点运算还需要单独控制运算中的除法、求和、差值及舍入；本章的有理式证书只包含已明确规定的实数不确定量。区分这几类误差来源，可以避免在计算过程未经验证时误把理论公式当成最终机器误差上界。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　三个节点的重心权。** 取节点 $1,0,-1$，分别依 (32.1) 与 (32.4) 计算重心权重，核对比例是否相同。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　常值与共同尺度。** 假设全部 $y_j=5$ 且使用任意非零权重，只要商的分母不为零，证明输出仍为五。若准确权重整体乘 $-7$，非节点输出是否改变？

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　具体扰动界。** 某节点配置已认证 $\Lambda_N\le2$，权重相对误差 $\eta=1/100$、数据误差 $\delta=1/200$，准确数据中心化半范围 $R=1$。用 (32.11) 给严格的统一误差数值上界，并核查分母安全条件。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　扰动权重可以改变多项式。** 在两节点 $-1,1$ 处给数据 $0,1$，正确重心权重可取 $(-1,1)$。若改为 $(-1,2)$，求非节点的扰动重心商，计算 $x=0$ 处与准确插值的差；说明输出不再是原来的一次插值。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　权重的节点间距证书。** 对三个互异节点，原最小间距 $\Delta=1/2$，每个节点变化至多 $\epsilon=1/100$。求 $\tau$ 和 (32.12) 的权重比例界；说明这个界单独是否足以认证同时移动节点后的插值多项式误差。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
