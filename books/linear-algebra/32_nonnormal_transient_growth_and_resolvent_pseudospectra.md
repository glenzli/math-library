# 第三十二章　谱都在左边，为什么一开始还会放大

非正规矩阵的谱不能单独控制其生成的矩阵指数的短时增长，即使所有特征值实部均为负，也可能出现瞬态放大。本章利用数值域的实部上界确定 欧氏算子范数的初始增长率及指数估计，再研究数值域外的预解界、伪谱的扰动刻画及二阶 Jordan 块的精确公式。

## 32.1 Hermitian 部分控制瞬间伸缩

设
$$
 \mu_2(A)=\lambda_{\max}\left(\frac{A+A^*}{2}\right)
          =\max_{z\in W(A)}\operatorname{Re}z .
 \tag{32.1}
$$

**定理 32.1（欧氏瞬态上界与锐初始率）。** 对 $t\ge0$，
$$
 \|e^{tA}\|_2\le e^{t\mu_2(A)},\qquad
 \lim_{t\downarrow0}\frac{\|e^{tA}\|_2-1}{t}=\mu_2(A).
 \tag{32.2}
$$

**证明。** 对 $x(t)=e^{tA}x_0$ 有
$$
 \frac{d}{dt}\|x(t)\|_2^2
     =2\operatorname{Re}(x(t)^*Ax(t))
     \le 2\mu_2(A)\|x(t)\|_2^2.
$$
对上式使用积分因子 $e^{-2t\mu_2(A)}$ 并积分，对所有单位初值取上确界得到 (32.2) 的上界。为证下界，取一个在 (32.1) 达到最大值的单位向量 $u$。由 $e^{tA}u=u+tAu+O(t^2)$，
$\|e^{tA}u\|_2^2=1+2t\mu_2(A)+O(t^2)$；开方后以该单位向量的像范数作为算子范数的下界。所得上下界在 $t=0$ 的右导数相同，得第二式。

因此 $\mu_2(A)\le0$ 保证任意初值的欧氏范数不增加，而 $\mu_2(A)>0$ 时必存在使范数在充分短的正时间内增大的初值。即使所有特征值的实部都负，后者仍可能出现；该瞬态性质不能仅由非正规矩阵的特征值判断。

## 32.2 预解范数与小扰动下的谱

**命题 32.2（数值域外的预解界）。** 若 $z\notin W(A)$，则
$$
 \|(zI-A)^{-1}\|_2\le\frac{1}{\operatorname{dist}(z,W(A))}.
 \tag{32.3}
$$

**证明。** 每个特征值均属于 $W(A)$，因此 $zI-A$ 可逆。任取单位向量 $x$，Cauchy–Schwarz 不等式给
$$
 \|(zI-A)x\|_2\ge |x^*(zI-A)x|=|z-x^*Ax|
 \ge\operatorname{dist}(z,W(A)).
$$
对 $x$ 取下确界，左侧的下确界为最小奇异值，取倒数即得所需估计。

对 $\varepsilon>0$，定义 $\Lambda_\varepsilon(A)=\{z:s_{\min}(zI-A)<\varepsilon\}$。称为 $\varepsilon$-伪谱，包含原谱；在谱外等价于满足 $\|(zI-A)^{-1}\|_2>1/\varepsilon$ 的点集。由 (32.3)，该伪谱包含于 $W(A)$ 的开 $\varepsilon$ 邻域内。

**命题 32.3（最小谱扰动）。** 对固定 $z$，使 $z$ 成为 $A+E$ 的特征值所需的最小 $\|E\|_2$ 恰为 $s_{\min}(zI-A)$，可以由秩至多一的扰动达到。

**证明。** 若 $z$ 是 $A+E$ 的特征值，取单位特征向量 $x$，则 $\|(zI-A)x\|_2=\|Ex\|_2\le\|E\|_2$，因此下界成立。反向取使最小奇异值实现的单位向量 $x$，令 $E=((zI-A)x)x^*$，其范数为 $\|(zI-A)x\|_2$，而 $(A+E)x=zx$，故达到该下界。

由上述结果，伪谱具有矩阵谱扰动与预解算子范数两种等价刻画。经典的实例与讨论可参看 Trefethen 的 [Pseudospectra of Linear Operators](https://epubs.siam.org/doi/10.1137/S0036144595295284)。

## 32.3 一个 Jordan 块同时显示两种放大

令 $N=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$，$A_\kappa=-I+\kappa N$，其中 $\kappa\ge0$。其唯一特征值为 $-1$，而第三十一章的二阶公式表明数值域是以 $-1$ 为中心、半径 $\kappa/2$ 的闭圆盘。所以 $\mu_2(A_\kappa)=-1+\kappa/2$。

**命题 32.4（精确的瞬态与伪谱半径）。** 对所有 $t\ge0$，
$$
 \|e^{tA_\kappa}\|_2
 =e^{-t}\frac{\sqrt{4+\kappa^2t^2}+\kappa t}{2}.
 \tag{32.4}
$$
若 $\kappa>2$，最大值在 $t_*=\sqrt{1-4/\kappa^2}$ 取得；若 $\kappa\le2$，最大值在 $t=0$。并且
$$
 \Lambda_\varepsilon(A_\kappa)
   =\{z:|z+1|<\sqrt{\varepsilon(\kappa+\varepsilon)}\}.
 \tag{32.5}
$$

**证明。** $N^2=0$ 可得 $e^{tA_\kappa}=e^{-t}(I+\kappa tN)$。对 $q\ge0$，$I+qN$ 的 Gram 矩阵的迹为 $2+q^2$、行列式为 $1$，故最大奇异值为 $(\sqrt{4+q^2}+q)/2$。代入 $q=\kappa t$ 得 (32.4)；其对数导数等于 $-1+\kappa/\sqrt{4+\kappa^2t^2}$，根据对数导数的符号即可确定最大值的取得时刻。

对 $w=z+1$，$(zI-A_\kappa)^*(zI-A_\kappa)$ 的迹是 $2|w|^2+\kappa^2$，行列式是 $|w|^4$；由二次方程，两奇异值为 $(\sqrt{\kappa^2+4|w|^2}\pm\kappa)/2$。较小奇异值严格小于 $\varepsilon$，当且仅当 $|w|^2<\varepsilon(\kappa+\varepsilon)$，得到 (32.5)。

若 $\kappa=0$，伪谱为半径 $\varepsilon$ 的圆盘；对任意固定 $\kappa>0$，当扰动阈值趋于零时，半径具有 $\sqrt{\varepsilon}$ 的量级。伪谱的这一尺度性质不同于瞬态增长发生的条件：即使 $0<\kappa\le2$、欧氏范数从不增长，伪谱半径仍具有平方根量级。

## 32.4 习题

<div data-mb-exercise="ch32-ex01">

**32.1** 取 $A=\operatorname{diag}(-1,1)$，$z=is$、$s>0$。比较预解的精确范数与 (32.3) 的上界，考察 $s$ 趋于零时数值域上界与准确值的差异。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2** 若 $\mu_2(A)\le-\alpha<0$，且输入 $f:[0,\infty)\to\mathbb C^n$ 局部可积，几乎处处满足 $\|f(t)\|_2\le F$，对 $\dot x=Ax+f(t)$ 的绝对连续解由变参数公式给出依赖 $\|x(0)\|$、$\alpha,F$ 的范数上界。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3** 取 $\kappa=3$。算出最大瞬态放大的时刻、倍数，并解释它为何大于 $1$，尽管矩阵的特征值全为 $-1$。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4** 取 $\varepsilon=1/4$，比较 $\kappa=0$ 与 $\kappa=2$ 的伪谱半径。点 $z=-1+1/2$ 落在哪一个伪谱里？并由其最小奇异值判定是否存在范数小于 $\varepsilon$ 的矩阵扰动使该点成为扰动后矩阵的特征值。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5** 对 $\kappa=4$，取 $D=\operatorname{diag}(1,1/4)$。先求 $D^{-1}A_\kappa D$ 的欧氏对数范数 $\mu_2$，再分别在加权范数 $\|x\|_D=\|D^{-1}x\|_2$ 和原欧氏范数中给出衰减界。说明该估计为何与原 欧氏范数下的瞬态增长不矛盾。

</div>

[查看习题解答](SOLUTIONS.md#第三十二章)
