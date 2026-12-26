# 第四十一章　多维 Gaussian 的运输—熵不等式如何从一维拼接：条件分位数耦合与 Lipschitz 集中

上一章使用单调分位数变换证明一维标准 Gaussian 的锐运输—熵不等式。现在目标分布即使具有复杂的多维相依关系，而参考 Gaussian 仍是各坐标独立的乘积分布，是否还能够保持相同的统一常数？本章采用条件概率与逐坐标分位数构造一个联合耦合，将二次代价逐坐标相加、把相对熵按条件链式法则分解，从而完全避免要求目标也是乘积。随后通过熵变分公式把这一比较转成 Lipschitz 函数的指数矩与尾概率界，展示两个概率分析工具之间的精确联系。

## 41.1　乘积参考下的条件熵链式法则

记 $\gamma_d=\gamma^{\otimes d}$，其中 $\gamma=N(0,1)$。对目标概率 $\mu\ll\gamma_d$，令 $f=d\mu/d\gamma_d$，假设 $D(\mu\Vert\gamma_d)<\infty$。由于 $\int e^{\lambda\|x\|^2}d\gamma_d<\infty$ 当 $0<\lambda<1/2$，上一章式 (40.8) 的同一证明给目标有有限二阶矩。

记 $\mu_{<j}$ 为前 $j-1$ 坐标的边缘律，$\mu_j(\,\cdot\,|y_{<j})$ 为第 $j$ 坐标在前面坐标取值 $y_{<j}$ 时的正规条件概率，$j=1$ 时理解为第一边缘律。由于 $\mu$ 有相对于乘积 Gaussian 的密度，可显式定义边缘密度
$f_{\le j}(y_{\le j})=\int f(y_{\le j},x_{>j})\,d\gamma^{\otimes(d-j)}(x_{>j})$，且 $f_{<j}$ 相应为前一步边缘密度（初始 $f_{<1}=1$）。在 $f_{<j}>0$ 的历史上，

$$
 f_j(y_j|y_{<j})=\frac{f_{\le j}(y_{\le j})}{f_{<j}(y_{<j})}
$$

是关于 $\gamma$ 的条件概率密度；零边缘质量历史可任选一个条件律，因为它们不影响 $\mu$ 下的积分。

**引理 41.1（相对乘积参考测度的熵条件分解）。** 在有限熵条件下，

$$
 D(\mu\Vert\gamma_d)
   =\sum_{j=1}^d
       \int D(\mu_j(\,\cdot\,|y_{<j})\Vert\gamma)
                                       \,d\mu_{<j}(y_{<j}).
 \tag{41.1}
$$

**证明。** 先看一次分组，即联合密度 $f_{AB}=f_A f_{B|A}$，相对参考为 $\gamma_A\otimes\gamma_B$。在正 $\mu$ 质量支持上两因子均正，故 $\log f_{AB}=\log f_A+\log f_{B|A}$。边缘密度的熵由 Jensen 控制不超过联合熵，其负部也可积（$x\log x\ge-1/e$），所以 $\log f_A$ 在联合概率下绝对可积。联合的 $\log f_{AB}$ 也绝对可积。因此 $\log f_{B|A}$ 在联合概率下绝对可积，合法按 Fubini 积分，得到联合熵为边缘熵加条件熵的平均。条件熵非负，且平均有限。逐个坐标递推此分组公式即得 (41.1)。证毕。

尤其对每个 $j$，条件熵对 $\mu_{<j}$ 几乎处处有限。由于参考是一维标准 Gaussian，上一章的不等式适用于这些条件分布。

## 41.2　用独立均匀变量拼接逐坐标耦合

取独立均匀变量 $U_1,\ldots,U_d$ 于 $(0,1)$。设标准 Gaussian 分布函数为 $\Phi$。令

$$
 X_j=\Phi^{-1}(U_j),
$$

则 $X=(X_1,\ldots,X_d)$ 具有乘积律 $\gamma_d$。现在递归构造目标坐标：

$$
 Y_j=F^{-1}_{j|Y_{<j}}(U_j),
 \tag{41.2}
$$

其中 $F_{j|y_{<j}}$ 是目标条件律 $\mu_j(\cdot|y_{<j})$ 的分布函数，而广义分位数定义为 $\inf\{x:F(x)\ge u\}$。在历史零概率处用任意预定条件律补齐。此分位数可选成可测函数：对实数 $t$，事件 $\{F^{-1}_{j|y}(u)\le t\}$ 等价于 $u\le F_{j|y}(t)$（在 $(0,1)$ 上按广义分位数的通常约定），右侧对 $(y,u)$ 可测；检验有理数 $t$ 就足以保证实值映射可测。

由于 $Y_{<j}$ 仅依赖前面的均匀变量，$U_j$ 与之独立，故在给定历史 $Y_{<j}=y_{<j}$ 后，$X_j$ 仍具有标准 Gaussian 分布，而 $Y_j$ 的条件律为目标条件律。由逐步条件化可知 $Y$ 整体恰服从 $\mu$（迭代积分核便能恢复其联合密度）。所以 $(X,Y)$ 是一个合法的全维耦合，即使 $Y$ 的不同坐标并不独立。

在每个条件历史中，这一维耦合恰是上一章讨论的 Gaussian 分位数耦合。由几乎处处有限的条件熵，可以直接使用一般概率律的分位数耦合代价界 (40.10)，无需证明这个耦合在多维甚至一维的最优性。

因此对几乎每个历史，

$$
 \mathbb E[(X_j-Y_j)^2\,|\,Y_{<j}]
       \le2D(\mu_j(\,\cdot\,|Y_{<j})\Vert\gamma).
 \tag{41.3}
$$

注意整个拼接耦合未必是多维最优耦合；但为了证明多维最优代价的上界，展示任意一个满足代价控制的合法耦合就足够。

## 41.3　无维数损失的 Gaussian 运输—熵不等式

**定理 41.2（乘积 Gaussian 的运输—熵不等式）。** 对任意有限维 $d\ge1$ 的标准 Gaussian 参考 $\gamma_d$ 和满足有限相对熵的目标概率 $\mu$，

$$
 W_2(\mu,\gamma_d)^2\le 2D(\mu\Vert\gamma_d).
 \tag{41.4}
$$

该常数二与维数无关，并且锐利。

**证明。** 取第41.2节构造的全维耦合，平方欧氏距离恰为各坐标平方差之和，所以

$$
 \begin{aligned}
 W_2^2(\mu,\gamma_d)
 &\le \mathbb E\|X-Y\|^2
    =\sum_{j=1}^d\mathbb E(X_j-Y_j)^2\\
 &\le 2\sum_{j=1}^d
       \int D(\mu_j(\,\cdot\,|y_{<j})\Vert\gamma)
                           \,d\mu_{<j}(y_{<j})\\
 &=2D(\mu\Vert\gamma_d).
 \end{aligned}
$$

第二个不等式是 (41.3) 后取全期望，最后为 (41.1)。

对任意非零平移向量 $c\in\mathbb R^d$，取 $\mu=N(c,I_d)$。由密度比 $e^{c\cdot x-\|c\|^2/2}$ 及其均值 $c$，有 $D(\mu\Vert\gamma_d)=\|c\|^2/2$。而平移耦合给距离平方至多 $\|c\|^2$，再由任意耦合的差向量均值为 $c$ 及 Jensen 不等式得距离恰为 $\|c\|^2$，故常数锐。证毕。

若参考为一般非退化 Gaussian $\gamma_\Sigma=N(m,\Sigma)$，其中 $\Sigma>0$，则通过白化 $y=\Sigma^{-1/2}(x-m)$，相对熵在可逆坐标变换下保持（密度比按同一映射变换），而白化后的普通二次距离即原空间的加权距离。故

$$
 W_{2,\Sigma^{-1}}(\mu,\gamma_\Sigma)^2
                       \le 2D(\mu\Vert\gamma_\Sigma),
 \tag{41.5}
$$

其中 $W_{2,\Sigma^{-1}}$ 使用代价 $(x-y)^{\mathsf T}\Sigma^{-1}(x-y)$。又由 $\|v\|^2\le\lambda_{\max}(\Sigma)v^{\mathsf T}\Sigma^{-1}v$，取耦合下确界得

$$
 W_2(\mu,\gamma_\Sigma)^2
                  \le2\lambda_{\max}(\Sigma)D(\mu\Vert\gamma_\Sigma).
 \tag{41.6}
$$

普通欧氏度量中的常数也是锐的：选择相对于 $\gamma_\Sigma$ 的平移方向为 $\Sigma$ 最大本征向量，熵为平移向量的 $\Sigma^{-1}$ 加权平方的一半，而普通 $W_2^2$ 为其普通平方。

## 41.4　从运输—熵界得到 Lipschitz 指数矩

对实函数 $g$，若 $|g(x)-g(y)|\le L\|x-y\|$，称其为 $L$-Lipschitz。于是对任意概率耦合 $(X,Y)$，

$$
 |\mathbb E g(X)-\mathbb E g(Y)|
 \le L\mathbb E\|X-Y\|\le L\sqrt{\mathbb E\|X-Y\|^2}.
$$

对所有耦合取下确界并用 (41.4)，给

$$
 \left|\int g\,d\mu-\int g\,d\gamma_d\right|
           \le L\sqrt{2D(\mu\Vert\gamma_d)} .
 \tag{41.7}
$$

这里有限熵保证目标有有限二阶矩，所以 Lipschitz 函数至多线性增长，两个积分都合法。

令 $g$ 先为有界 Lipschitz 函数，记 $g_0=g-\int g\,d\gamma_d$。对任意实 $\lambda$，取倾斜概率

$$
 d\mu_\lambda=
          \frac{e^{\lambda g_0}}{\int e^{\lambda g_0}d\gamma_d}
                         d\gamma_d .
$$

因 $g_0$ 有界，其密度比上下有界，熵为有限且

$$
 \log\int e^{\lambda g_0}d\gamma_d
       =\lambda\int g_0\,d\mu_\lambda
                                  -D(\mu_\lambda\Vert\gamma_d).
$$

由 (41.7)，若记 $D=D(\mu_\lambda\Vert\gamma_d)\ge0$，右边不超过 $|\lambda|L\sqrt{2D}-D$，该标量式因完成平方而至多 $\lambda^2L^2/2$。

**定理 41.3（Gaussian Lipschitz 指数矩界）。** 任意实 $L$-Lipschitz 函数 $g$（不要求有界）满足

$$
 \int e^{\lambda(g-\int g\,d\gamma_d)}d\gamma_d
                 \le e^{\lambda^2L^2/2},\quad \lambda\in\mathbb R.
 \tag{41.8}
$$

**证明。** 有界 $g$ 的结论已在上面得到。对一般 Lipschitz 函数令 $g_M=\max(-M,\min(g,M))$，它仍是 $L$-Lipschitz 且有界，并逐点趋于 $g$。由至多线性增长，$\int|g|d\gamma_d<\infty$，故 $\int g_M d\gamma_d\to\int g d\gamma_d$。对 (41.8) 的左端应用 Fatou 引理（被积函数非负且逐点趋向目标函数），得相同上界。证毕。

这个证明没有预先引用 Gaussian 集中，而是从运输控制与有限熵的倾斜变分式直接推出。它与 Gaussian 对数 Sobolev 不等式也有经典联系（例如第三十四章的熵耗散可给另一条证明），但本章所需结论已经由上述自足的一维和乘积分解获得。

## 41.5　尾概率、方差及锐例

若 $L>0$，对任意 $t>0,\lambda>0$，从 Markov 不等式及 (41.8) 得

$$
 \gamma_d\{g-\mathbb E_{\gamma_d}g\ge t\}
   \le e^{-\lambda t+\lambda^2L^2/2}.
$$

右侧在 $\lambda=t/L^2$ 处最小，故

$$
 \gamma_d\{g-\mathbb E_{\gamma_d}g\ge t\}
             \le e^{-t^2/(2L^2)}.
 \tag{41.9}
$$

将 $g$ 换成 $-g$ 同样得到左尾，进而双尾概率至多 $2e^{-t^2/(2L^2)}$。若 $L=0$，$g$ 恒定，任何正偏差事件均为空集，所以没有除以零的问题。

由于 Lipschitz 函数至多线性增长，Gaussian 使其对任意有界 $\lambda$ 区间有统一指数可积支配，故可对指数矩在零处微分。用
$\log\mathbb E e^{\lambda(g-\mathbb E g)}
      =\lambda^2\operatorname{Var}(g)/2+o(\lambda^2)$
与 (41.8) 比较，得到 $\operatorname{Var}_{\gamma_d}(g)\le L^2$。取线性函数 $g(x)=v\cdot x$，则 $L=\|v\|$，其在 $\gamma_d$ 下正好为 $N(0,L^2)$，所以 (41.8) 和方差上界均严格取到。这证明指数矩中的统一常数不能改小；尾概率界本身不要求线性函数在每个有限阈值上取等，因为 Markov 优化通常有额外余量。

**小结。** 乘积参考使相对熵按条件链式法则分解，而逐坐标共用均匀变量的分位数耦合使二次代价相加。因此一维 Gaussian 运输—熵界可以无维数损失地扩张到任意多维相依目标。通过有限熵的倾斜变分式，运输控制又直接转化为 Lipschitz 指数矩、尾概率和方差保证。

## 习题

<div data-mb-exercise="ch41-ex01">

令 $\mu=N(c,I_d)$，其中 $c=(1,-2,3)$（取 $d=3$）。求相对熵及到 $\gamma_3$ 的二阶距离平方，并核查 (41.4)。

</div>

<div data-mb-exercise="ch41-ex02">

设参考为 $\gamma_\Sigma=N(0,\operatorname{diag}(1,4))$。求 (41.6) 中的欧氏距离系数，并选择一个非零平移目标验证锐性。

</div>

<div data-mb-exercise="ch41-ex03">

若目标概率也是乘积律 $\mu=\mu_1\otimes\mu_2$，证明相对熵的条件分解退化为两边缘相对熵之和。说明逐坐标分位数构造的二次成本如何相加。

</div>

<div data-mb-exercise="ch41-ex04">

设 $g$ 关于 Euclid 距离为 $2$-Lipschitz。由 (41.8) 与 (41.9)，给中心化函数的指数矩在 $\lambda=1/2$ 时的上界，以及偏差 $t=6$ 的双尾概率上界。

</div>

<div data-mb-exercise="ch41-ex05">

令 $g(x)=\|x\|$ 为 $d$ 维欧氏范数。证明它是 $1$-Lipschitz，并由本章定理给 $\operatorname{Var}_{\gamma_d}(\|X\|)$ 及 $\gamma_d\{\|X\|-\mathbb E\|X\|\ge 2\}$ 的上界。为何这些上界不随维数改变？

</div>
