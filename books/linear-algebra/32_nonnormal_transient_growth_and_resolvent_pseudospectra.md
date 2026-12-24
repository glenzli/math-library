# 第三十二章　谱都在左边，为什么一开始还会放大

一个二维系统的两个特征值都等于负一，却能在运动刚开始时使长度增长；很久以后，这个系统仍然衰减。谱告诉我们长期指数率，但不能独自说明朝哪个方向开始、短期会放大多少。数值域的最右边界恰好给出初始增长率，而且在复平面上还划出一个区域：离它越远，求预解线性方程就越不会放大误差。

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
乘以 $e^{-2t\mu_2(A)}$ 后积分，逐个初值给出 (32.2) 的上界。反向挑一个在 (32.1) 达到最大值的单位向量 $u$。由 $e^{tA}u=u+tAu+O(t^2)$，
$\|e^{tA}u\|_2^2=1+2t\mu_2(A)+O(t^2)$；开方后用该向量给算子范数下界。上下界在 $t=0$ 的右导数相同，得第二式。

因此 $\mu_2(A)\le0$ 保证任意初值的欧氏长度不增加，而 $\mu_2(A)>0$ 时一定存在会在短时间增长的初值。即使所有特征值的实部都负，后者仍可能出现；这是特征向量不正交时需要另外检查的性质。

## 32.2 预解范数与小扰动下的谱

**命题 32.2（数值域外的预解界）。** 若 $z\notin W(A)$，则
$$
 \|(zI-A)^{-1}\|_2\le\frac{1}{\operatorname{dist}(z,W(A))}.
 \tag{32.3}
$$

**证明。** 每个特征值都在 $W(A)$ 内，故此时 $zI-A$ 可逆。任取单位向量 $x$，Cauchy–Schwarz 不等式给
$$
 \|(zI-A)x\|_2\ge |x^*(zI-A)x|=|z-x^*Ax|
 \ge\operatorname{dist}(z,W(A)).
$$
对 $x$ 取下确界，左侧为最小奇异值；取倒数即得。

对 $\varepsilon>0$，定义 $\Lambda_\varepsilon(A)=\{z:s_{\min}(zI-A)<\varepsilon\}$。这叫 $\varepsilon$-伪谱，包含原谱；在谱外也就是 $\|(zI-A)^{-1}\|_2>1/\varepsilon$ 的位置。由 (32.3)，它始终包含在 $W(A)$ 的开 $\varepsilon$ 邻域内。

**命题 32.3（最小谱扰动）。** 对固定 $z$，使 $z$ 成为 $A+E$ 的特征值所需的最小 $\|E\|_2$ 恰为 $s_{\min}(zI-A)$，可以由秩至多一的扰动达到。

**证明。** 若 $z$ 是 $A+E$ 的特征值，取单位特征向量 $x$，则 $\|(zI-A)x\|_2=\|Ex\|_2\le\|E\|_2$，因此下界成立。反过来取达到最小奇异值的单位向量 $x$，令 $E=((zI-A)x)x^*$，其范数为 $\|(zI-A)x\|_2$，而 $(A+E)x=zx$，正好达到这个下界。

伪谱因而可以用扰动后的谱来理解，也可以用解线性方程时的放大来理解。经典的实例与讨论可参看 Trefethen 的 [Pseudospectra of Linear Operators](https://epubs.siam.org/doi/10.1137/S0036144595295284)。

## 32.3 一个 Jordan 块同时显示两种放大

令 $N=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$，$A_\kappa=-I+\kappa N$，其中 $\kappa\ge0$。它的谱始终只有 $-1$，而第三十一章的二阶公式给数值域是以 $-1$ 为心、半径 $\kappa/2$ 的闭圆盘。所以 $\mu_2(A_\kappa)=-1+\kappa/2$。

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

**证明。** $N^2=0$ 给 $e^{tA_\kappa}=e^{-t}(I+\kappa tN)$。对 $q\ge0$，$I+qN$ 的 Gram 矩阵的迹为 $2+q^2$、行列式为 $1$，故最大奇异值为 $(\sqrt{4+q^2}+q)/2$。代入 $q=\kappa t$ 得 (32.4)；其对数导数等于 $-1+\kappa/\sqrt{4+\kappa^2t^2}$，由符号可判定最大时刻。

对 $w=z+1$，$(zI-A_\kappa)^*(zI-A_\kappa)$ 的迹是 $2|w|^2+\kappa^2$，行列式是 $|w|^4$；由二次方程，两奇异值为 $(\sqrt{\kappa^2+4|w|^2}\pm\kappa)/2$。较小的一项严格小于 $\varepsilon$，恰当且仅当 $|w|^2<\varepsilon(\kappa+\varepsilon)$，得到 (32.5)。

若 $\kappa=0$，伪谱就是半径 $\varepsilon$ 的圆盘；对任意固定 $\kappa>0$，小扰动时半径按 $\sqrt{\varepsilon}$ 缩小。这个区别与瞬态增长的开关并不相同：即使 $0<\kappa\le2$、欧氏长度从不增长，伪谱的局部半径仍有平方根尺度。

## 32.4 习题

<div data-mb-exercise="ch32-ex01">

**32.1** 取 $A=\operatorname{diag}(-1,1)$，$z=is$、$s>0$。比较预解的精确范数与 (32.3) 的上界，并让 $s$ 趋零说明数值域界可松到何种程度。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2** 若 $\mu_2(A)\le-\alpha<0$，且输入 $f(t)$ 的欧氏范数不超过 $F$，对 $\dot x=Ax+f(t)$ 由变参数公式给出依赖 $\|x(0)\|$、$\alpha,F$ 的范数上界。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3** 取 $\kappa=3$。算出最大瞬态放大的时刻、倍数，并解释它为何大于 $1$，尽管矩阵的特征值全为 $-1$。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4** 取 $\varepsilon=1/4$，比较 $\kappa=0$ 与 $\kappa=2$ 的伪谱半径。点 $z=-1+1/2$ 落在哪一个伪谱里？并由其最小奇异值检查是否真能用范数小于 $\varepsilon$ 的矩阵扰动达到。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5** 对 $\kappa=4$，取 $D=\operatorname{diag}(1,1/4)$。先求 $D^{-1}A_\kappa D$ 的欧氏对数范数 $\mu_2$，再分别在加权范数 $\|x\|_D=\|D^{-1}x\|_2$ 和原欧氏范数中给出衰减界。为何它不否定原欧氏范数中的瞬态增长？

</div>

[查看习题解答](SOLUTIONS.md#第三十二章)
