# 第四十三章　多维 Gaussian 运输—熵不等式的全部等号情形

第四十一章利用条件熵链式法则与逐坐标分位数耦合建立了多维 Gaussian 的锐不等式，上一章则完整解决了一维有限熵目标的等号：只有参考 Gaussian 的平移才取等。现在利用这两个结论证明任意有限维标准 Gaussian 的等号同样只能是平移，而不用引入多维最优运输映射的额外正则性或结构定理。

## 43.1　条件代价与全局最优代价之间的两个缺口

令标准参考 $\gamma_d=\gamma^{\otimes d}$，目标概率 $\mu$ 具有有限相对熵。依第四十一章，它也有有限二阶矩。取任意一个坐标顺序（暂记为 $1,\dots,d$），以 $\mu_{<j}$ 表示前 $j-1$ 个坐标的边缘律，条件律为 $\mu_j(\cdot\mid y_{<j})$。根据 (41.1)，
$$
 D(\mu\|\gamma_d)=\sum_{j=1}^d
       \int D(\mu_j(\cdot\mid y_{<j})\|\gamma)\,d\mu_{<j}.
 \tag{43.1}
$$
每项非负且有限，所以条件熵几乎处处有限。

在这个次序下作第四十一章的条件分位数耦合 $(X,Y)$。上一章已证明一维分位耦合最优，因而该构造的全维平方代价恰为
$$
 C_{\rm tri}=\mathbb E\|X-Y\|^2
     =\sum_{j=1}^d\int W_2^2(\mu_j(\cdot\mid y_{<j}),\gamma)\,d\mu_{<j}.
 \tag{43.2}
$$
这个全维耦合不一定最优，但其代价不小于全维最优值 $W_2^2(\mu,\gamma_d)$。

定义标准非负缺口
$$
 \mathcal E_d(\mu)=D(\mu\|\gamma_d)-\tfrac12W_2^2(\mu,\gamma_d).
$$
由相加相减 (43.2) 的一半，得到精确恒等式
$$
 \mathcal E_d(\mu)=
 \sum_{j=1}^d\int \mathcal E_1(\mu_j(\cdot\mid y_{<j}))\,d\mu_{<j}
 +\tfrac12(C_{\rm tri}-W_2^2(\mu,\gamma_d)).
 \tag{43.3}
$$
第一部分非负由定理42.3；第二部分非负来自全维最优值的定义。它区分两种可能产生严格不等式的来源：某个条件律不是一维平移导致一维缺口正，或者逐坐标耦合并没有给出全维的最小代价。下文只需用到第一组条件，不用判定何时一般的逐坐标耦合全维最优。

## 43.2　全部等号由全方差恒等式判定

**定理 43.1（标准 Gaussian 的完整等号刻画）。** 任意有限维 $d\ge1$ 和满足 $D(\mu\|\gamma_d)<\infty$ 的概率，均有
$$
 W_2^2(\mu,\gamma_d)=2D(\mu\|\gamma_d)
 \quad\Longleftrightarrow\quad
 \mu=N(c,I_d)\ \text{对某个 } c\in\mathbb R^d .
 \tag{43.4}
$$

**证明。** 对 $d=1$，定理42.3 已证明。对于一般 $d$，假定左边等号成立，即 $\mathcal E_d=0$。在 (43.3) 中每个非负项都必须为零。根据定理42.3，对任意固定次序及每个 $j$，条件律 $\mu_j(\cdot\mid y_{<j})$ 几乎处处是方差一的 Gaussian 平移。

尤其任一原坐标 $Y_i$ 均可选择为第一坐标。标准 Gaussian 乘积参考及全维欧氏距离在坐标排列下不变，所以无论怎样排列，等号仍成立，且 (43.3) 的论证适用。该次序的第一条件律就是 $Y_i$ 的边缘律。因此每个坐标的边缘都是方差一的 Gaussian 平移，从而
$$
 \operatorname{Var}(Y_i)=1,\qquad i=1,\dots,d.
 \tag{43.5}
$$

现在固定一个次序 $1,\dots,d$。由第一段，给定 $Y_{<j}$ 后，$Y_j$ 的条件方差几乎必为一。使用全方差恒等式（所有二阶矩有限）：
$$
 \operatorname{Var}(Y_j)
 =\mathbb E\operatorname{Var}(Y_j\mid Y_{<j})
        +\operatorname{Var}\bigl(\mathbb E(Y_j\mid Y_{<j})\bigr).
$$
左边由 (43.5) 等于一，第一项也等于一，所以条件均值的方差为零，因而几乎必然为一个确定数 $c_j=\mathbb EY_j$。给定历史的分布已经知道是方差一的 Gaussian，确定条件均值后即得
$$
 \mu_j(\cdot\mid Y_{<j})=N(c_j,1)
       \quad\text{几乎必然},
$$
不再依赖历史。由逐个坐标的条件分布相乘，$\mu=\bigotimes_j N(c_j,1)=N(c,I_d)$。

反向，如果 $\mu=N(c,I_d)$，其相对于参考的密度比为 $e^{c\cdot y-\|c\|^2/2}$，故 $D(\mu\|\gamma_d)=\|c\|^2/2$。平移耦合 $Y=X+c$ 达到代价 $\|c\|^2$，而任意耦合的均值差为 $c$，Jensen 不等式给代价至少 $\|c\|^2$，所以 $W_2^2=\|c\|^2=2D$。证毕。

这条证明中“任意重新排列坐标后再次使用条件分解”很重要。如果固定一种次序，仅从条件方差恒一推不出条件均值恒定：例如取 $Y_1=X_1$、$Y_2=X_2+h(X_1)$，$X_1,X_2$ 为独立标准 Gaussian，非恒定的平方可积 $h$ 给第二坐标条件方差一，但边缘方差为 $1+\operatorname{Var}(h(X_1))>1$，并不满足 (43.5)。因此该模型不能使全局缺口为零。

## 43.3　一般协方差参考与加权距离的等号

设 $\Sigma>0$ 是实对称正定矩阵，参考为 $\gamma_{\Sigma,m}=N(m,\Sigma)$。记 $W_{2,\Sigma^{-1}}$ 的平方代价为
$$
 (x-y)^{\mathsf T}\Sigma^{-1}(x-y).
$$
可逆仿射变换 $B(x)=\Sigma^{-1/2}(x-m)$ 将参考测度送到 $\gamma_d$，并保持相对熵，因为变换的密度 Jacobian 在密度比中抵消；代价则恰变为普通欧氏平方距离（耦合通过坐标映射在两问题之间双射）。由定理43.1 得

**推论 43.2（加权距离的等号）。** 若 $D(\mu\|\gamma_{\Sigma,m})<\infty$，则
$$
 W_{2,\Sigma^{-1}}^2(\mu,\gamma_{\Sigma,m})
       \le 2D(\mu\|\gamma_{\Sigma,m}),
$$
且等号当且仅当 $\mu=N(m+c,\Sigma)$ 对某个 $c\in\mathbb R^d$。

**证明。** 白化后应用 (43.4)，等号恰在目标白化为 $N(a,I_d)$ 时成立；逆变换给 $\mu=N(m+\Sigma^{1/2}a,\Sigma)$，即所述平移族。证毕。

这里的权矩阵固定就是参考协方差的逆。若改为原坐标的普通欧氏距离，等号情形会进一步受到方向限制。

## 43.4　普通欧氏距离中的最大特征值方向

记 $\lambda_{\max}$ 为 $\Sigma$ 的最大特征值，$E_{\max}=\ker(\Sigma-\lambda_{\max}I)$ 为其整个本征空间。对任意 $z\in\mathbb R^d$，
$\|z\|^2\le\lambda_{\max}z^{\mathsf T}\Sigma^{-1}z$，故运输距离满足
$$
 W_2^2(\mu,\gamma_{\Sigma,m})
 \le\lambda_{\max}W_{2,\Sigma^{-1}}^2(\mu,\gamma_{\Sigma,m})
 \le 2\lambda_{\max}D(\mu\|\gamma_{\Sigma,m}).
 \tag{43.6}
$$

**定理 43.3（欧氏距离等号方向）。** 在有限相对熵的条件下，(43.6) 最左与最右取等，当且仅当 $\mu=N(m+c,\Sigma)$ 且 $c\in E_{\max}$（包括 $c=0$）。

**证明。** 若全链两端相等，则中间两个不等式都取等，因为 $\lambda_{\max}>0$。由推论43.2，目标必须是参考的平移 $c$。对这一族，直接用密度比得到 $D=\tfrac12c^{\mathsf T}\Sigma^{-1}c$，而平移耦合及 Jensen 不等式分别给普通距离平方 $\|c\|^2$ 与加权距离平方 $c^{\mathsf T}\Sigma^{-1}c$。故全链等号等价于
$$
 \|c\|^2=\lambda_{\max}c^{\mathsf T}\Sigma^{-1}c .
$$
按 $\Sigma$ 的正交本征分解展开 $c=\sum_i c_i v_i$，差额
$\lambda_{\max}c^{\mathsf T}\Sigma^{-1}c-\|c\|^2
=\sum_i(\lambda_{\max}/\lambda_i-1)c_i^2$ 的每项非负，且系数为零恰在 $\lambda_i=\lambda_{\max}$ 时成立，所以总差零恰为 $c\in E_{\max}$。反向若 $c$ 在该空间中，则两不等式同时取等。证毕。

这还说明常数锐性有具体的几何方向。若 $\Sigma$ 为标量单位阵，$E_{\max}$ 是全空间，任意平移方向都取等；若最大特征值是单重，则仅其对应的直线方向上的平移能够取等。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 证明 (43.3) 中第二个缺口非负，并说明若整个缺口为零，为什么每个条件一维缺口都必须几乎处处为零。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 取 $Y_1=X_1,Y_2=X_2+aX_1$，其中 $X_1,X_2$ 独立标准 Gaussian、$a\ne0$。验证在自然顺序下每个坐标条件律是标准 Gaussian 平移，但该双部目标不能使全维运输—熵不等式取等。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 解释为何定理43.1 的证明需要允许将任意原坐标放在第一个；再用全方差公式说明得到边缘方差一之后的关键步骤。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 设 $\Sigma=\operatorname{diag}(4,1)$，参考 $N(0,\Sigma)$。对于目标 $N((a,b),\Sigma)$，计算相对熵、普通 Wasserstein 距离平方，以及取等方向。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 若 $\Sigma=3I_d$，比较普通距离和加权距离的运输—熵不等式常数，说明为何任一平移均可在两者中取等。

</div>
