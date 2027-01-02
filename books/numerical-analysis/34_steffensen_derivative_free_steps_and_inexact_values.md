# 第三十四章　Steffensen 法及函数值扰动

上一章对三个已知迭代值做 Aitken 变换。将 Aitken 变换值用作下一次迭代的起点，可构造 Steffensen 求根方法。对标量方程，在当前点附近选取试点，以两点差商代替 Newton 法的导数。本章证明其局部收敛阶，并分析函数读数误差对差商的影响。

## 34.1　Steffensen 校正公式

给定 $f(x)=0$ 的求根问题和固定参数 $\gamma\in\mathbb R\setminus\{0\}$。若 $f(x)\ne0$，先取
$$
 y=x+\gamma f(x).
$$
若 $y$ 不在定义域内，则该步不可用；若 $y$ 在定义域内且 $f(y)=0$，直接返回 $y$。其余情形在差商非零时，用差商 $D=f[x,y]=(f(y)-f(x))/(y-x)$ 作一次 Newton 式校正：
$$
 x_+=x-\frac{f(x)}{D}
     =x-\frac{\gamma f(x)^2}{f(y)-f(x)}.
 \tag{34.1}
$$
这就是带尺度 $\gamma$ 的 Steffensen 步。若已经找到零点，先停止；若找不到可用的非零分母，该校正步无定义。

令 $G(x)=x+\gamma f(x)$。在 $(x,G(x),G(G(x)))$ 上使用式（33.1）时，一阶差分是 $\gamma f(x)$，二阶差分是 $\gamma(f(G(x))-f(x))$，故得到式（34.1）。几何上它仍是通过 $(x,f(x))$ 和 $(y,f(y))$ 的割线交点；与割线法不同，该方法不采用上一轮的旧点，而由当前残差决定试点 $y$。因此，普通割线法通常可复用上轮函数值，而此法一般需要在 $x$ 和 $y$ 各求值一次，故比较两种方法的计算量时需计入函数求值次数。

## 34.2　单根附近的二阶与三阶误差

**定理 34.1（局部收敛和误差系数）。** 设 $f$ 在开实区间 $J$ 上二次连续可微，$r\in J$ 满足 $f(r)=0$、$f'(r)\ne0$。固定 $\gamma\ne0$。从充分靠近 $r$ 的 $x$ 出发，反复应用式（34.1），每步或找到精确根，或有定义且继续留在这个小邻域内。写 $e=x-r$、$e_+=x_+-r$，则有局部上界 $|e_+|\le C_\gamma|e|^2$。一次校正的渐近误差系数为
$$
 e_+=\frac{f''(r)}{2f'(r)}\bigl(1+\gamma f'(r)\bigr)e^2+o(e^2).
 \tag{34.2}
$$
如果 $\gamma=-1/f'(r)$，则校正具有三阶局部误差上界，更准确地说
$$
 e_+=-\frac{f''(r)^2}{4f'(r)^2}e^3+o(e^3).
 \tag{34.3}
$$

**证明。** 先取包含 $r$ 的闭区间 $K\subset J$，使 $|f'|\ge\mu>0$、$|f'|\le L$、$|f''|\le M$。由中值定理，$|y-r|\le (1+|\gamma|L)|e|$；故若 $x$ 足够近，$x,y$ 都在 $K$ 中。且 $f(x)\ne0$ 时 $y\ne x$，斜率界保证差商不为零。应用 [割线误差公式](31_secant_convergence_and_false_position_stagnation.md)，得
$$
 |e_+|\le \frac{M}{2\mu}|e|\,|y-r|
          \le \frac{M(1+|\gamma|L)}{2\mu}|e|^2.
$$
若 $y=r$ 直接停止，这个上界也成立。再取半径足够小，使右边至多为 $|e|/2$，逐次保证新点在邻域内并收敛。若 $M=0$，上界为零而无须这项半径限制。

为求误差首项，记 $b=f'(r)$、$c=f''(r)/2$。有 $y-r=(1+\gamma b)e+\gamma ce^2+o(e^2)$。式（31.1）的二阶差商与一阶差商之比，随 $x,y\to r$ 趋于 $c/b$；二阶差商在重复节点的值按 [合流公式](27_hermite_genocchi_divided_differences_and_confluence.md)连续延拓。这给出式（34.2）。若 $1+\gamma b=0$，则 $y-r=\gamma ce^2+o(e^2)$，乘以 $e$ 和趋于 $c/b$ 的比率便得 $e_+=(\gamma c^2/b)e^3+o(e^3)$，即式（34.3）。

这项局部论证不要求 $\left|G'(r)\right|<1$。例如 $f(x)=x+x^2$、$r=0$、$\gamma=1$ 时，$G'(0)=2$，但式（34.2）的系数为 $2$，仍是二阶校正。若刚好知道 $f'(r)$，特定尺度还可以消掉二阶项；根处导数未知时，不能保证该三阶结论成立。

## 34.3　读数扰动与分母条件

设 $K$ 是一个含根 $r$ 的区间，$f$ 在包含 $K$ 的开区间上二次连续可微，$f(r)=0$，且在 $K$ 上有 $|f'|\ge\mu>0$、$|f'|\le L$、$|f''|\le M$。在 $x$ 处取得读数 $U$ 后，令实际取样位置为 $y=x+\gamma U$；若 $y\in K$，再取得读数 $V$。设 $|U-f(x)|\le\varepsilon$、$|V-f(y)|\le\varepsilon$；这里假定计算试点和商的算术是精确的，两次函数值读数才有绝对误差。这里 $\varepsilon\ge0$。若 $U=0$，则 $y=x$，差商无定义；读数为零本身不能保证 $f(x)=0$。对 $y\ne x$，令
$$
 D=f[x,y],\qquad \widehat D=\frac{V-U}{y-x}.
$$
注意 $D$ 也使用实际的 $y$，并非根据无噪函数值另行构造的试点。于是
$$
 |\widehat D-D|\le\frac{2\varepsilon}{|y-x|}.
 \tag{34.4}
$$

**命题 34.2（带噪步的可核验条件）。** 设 $x,y,r\in K$、$y\ne x$。若 $4\varepsilon\le\mu|y-x|$，则 $|\widehat D|\ge\mu/2$，且 $\widehat x_+=x-U/\widehat D$ 满足
$$
 |\widehat x_+-r|\le
 \frac{M}{2\mu}|x-r|\,|y-r|
 +\frac{2\varepsilon}{\mu}
 +\frac{4|f(x)|\varepsilon}{\mu^2|y-x|}.
 \tag{34.5}
$$
若同时 $\varepsilon\le |U|/2$，则最后一项可以用 $6\varepsilon/(\mu^2|\gamma|)$ 代替。

**证明。** 因 $|D|\ge\mu$，式（34.4）与假设给 $|\widehat D|\ge |D|-|\widehat D-D|\ge\mu/2$。将带噪步与同一节点对的精确割线步比较：
$$
 \left|\frac{U}{\widehat D}-\frac{f(x)}{D}\right|
 \le \frac{|U-f(x)|}{|\widehat D|}
   +\frac{|f(x)|\,|\widehat D-D|}{|D\widehat D|}.
$$
代入各界，再加上精确割线的误差界得到式（34.5）。若某个精确端点恰好是根，精确割线点就是该根，仍满足相同界。最后利用 $|y-x|=|\gamma||U|$ 与 $|f(x)|\le|U|+\varepsilon\le3|U|/2$ 即得简化的最后一项。

再用 $|y-r|\le(1+|\gamma|L)|x-r|+|\gamma|\varepsilon$，就得到一个二次项加上与 $\varepsilon$ 成正比的项。在一个固定有界邻域内，保持上述分母条件，且 $\varepsilon=O(|x-r|^2)$ 时，由上述界可推出带读数误差的一步二阶上界；这是一条在这些条件下的充分结论，并非误差阶的必要条件。在固定读数精度下，$|y-x|$ 可能降到分母条件不能保证的程度；进一步减小试点间距未必能改进误差界。

若已取得可靠的异号夹逼，可将校正值只作为 [第三十二章的预算保护](32_inverse_interpolation_and_certified_bisection_budgets.md) 使用的预测；在允许的内点获得可靠符号之后才更新区间。构造预测所需的新函数求值亦须计入总预算，不能直接将第三十二章仅使用已有样本的求值次数保证应用于整个过程。

## 34.4　习题

<div data-mb-exercise="ch34-ex01">

**习题 34.1（两种尺度的精确校正）。** 对 $f(x)=x+x^2$、$r=0$、$x=1/10$，分别取 $\gamma=1$ 和 $\gamma=-1$，精确计算 $y$ 与 $x_+$。说明两种尺度在这个根附近各自的主误差阶。

</div>

<div data-mb-exercise="ch34-ex02">

**习题 34.2（线性函数的一步精确性）。** 对线性函数 $f(x)=a(x-r)$，$a\ne0$。证明从任意 $x$ 出发，对任意 $\gamma\ne0$，精确 Steffensen 步至多一次即得根。说明这并不要求映射 $G(x)=x+\gamma f(x)$ 反复迭代时收敛。

</div>

<div data-mb-exercise="ch34-ex03">

**习题 34.3（重根的 Steffensen 收敛阶）。** 对重根问题 $f(x)=x^2$、$\gamma=-1$，从 $0<x<1$ 出发，写出一步更新的精确式。证明反复迭代收敛，求相邻误差比的极限。

</div>

<div data-mb-exercise="ch34-ex04">

**习题 34.4（带噪差商的分母条件）。** 令 $f(x)=x+x^2$、$K=[-1/5,1/5]$、$x=1/10$、$\gamma=-1$。取得读数 $U=111/1000$，按此选择 $y$ 并取得 $V=-11/1000$。验证两次读数误差均不超过 $1/1000$，核对命题 34.2 的分母条件，并求出带噪校正值。

</div>

<div data-mb-exercise="ch34-ex05">

**习题 34.5（一致偏差下的根误差）。** 取 $f(x)=x$、$\gamma=-1$。若每次读数都加上同一个非零偏移 $\varepsilon_0$，即用 $\widetilde f(z)=z+\varepsilon_0$ 代替 $f(z)$，求一次校正所得点；写出此后朴素地以读数为零停止时的实际根误差。

</div>

[本章习题解答](SOLUTIONS.md#第三十四章)
