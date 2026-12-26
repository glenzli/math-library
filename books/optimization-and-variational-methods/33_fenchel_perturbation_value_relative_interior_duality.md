# 第三十三章　通过扰动值函数建立 Fenchel 对偶：为什么相对内部能保证精确乘子

第三章从凸共轭建立了 $f(x)+g(Bx)$ 的弱对偶，第十三章用严格可行性和凸分离证明了一类光滑约束问题的精确乘子存在。本章将问题改写为一个以偏移量为变量的凸值函数，允许两个目标函数带有非光滑项及扩展实值约束。核心结论是：只要允许偏移的凸集在自身仿射包内真正围绕原点展开，且原最优值有限，就能在零偏移处找到支撑超平面。它既给出强 Fenchel 对偶，也给出精确的全局次梯度证书。

## 33.1　将偏移作为新的参数

令 $f:\mathbb R^n\to(-\infty,+\infty]$、$g:\mathbb R^m\to(-\infty,+\infty]$ 为真凸函数，$B:\mathbb R^n\to\mathbb R^m$ 为线性映射。定义扰动值函数

$$
 v(z)=\inf_x\{ f(x)+g(Bx+z)\},\qquad z\in\mathbb R^m .
 \tag{33.1}
$$

空可行集合的下确界按 $+\infty$；由于取下确界，即使两原函数都不取 $-\infty$，$v$ 仍有可能在某些 $z$ 取 $-\infty$。令可行偏移集

$$
 D=\operatorname{dom}g-B(\operatorname{dom}f).
 \tag{33.2}
$$

当且仅当 $z\in D$，存在 $x,w$ 使 $w=Bx+z$ 且两原函数值都有限。$D$ 是凸集：取两个见证 $(x_i,w_i)$ 的同样凸组合，即得新偏移的见证。$z\notin D$ 时 $v(z)=+\infty$；$z\in D$ 时 $v(z)<+\infty$，但未必有限。原问题值恰为 $p=v(0)$。

以第三章 Fenchel 共轭的记号，定义对偶目标

$$
 d(y)=-f^*(-B^{\mathsf T}y)-g^*(y),
 \qquad d_*=\sup_{y\in\mathbb R^m}d(y).
 \tag{33.3}
$$

两个共轭都可能为 $+\infty$，但不会为 $-\infty$，故 $d(y)$ 是明确的扩展实下界。弱对偶 $d_*\le p$ 已由第三章证明；这里要研究何时它相等、何时对偶上确界能在某个 $y$ 处取得。

## 33.2　可行偏移的相对内部排除负无穷值

称 $z_0$ 是凸集 $D$ 的相对内部点，若在仿射包 $\operatorname{aff}D$ 的相对度量下，存在半径正的开球以 $z_0$ 为中心包含在 $D$ 中。记 $\operatorname{ri}D$ 为全部这样的点。即使 $D$ 在整个 $\mathbb R^m$ 内的普通内部为空，它仍可能有非空相对内部。

**引理 33.1（扰动值函数的真凸性）。** 若 $0\in\operatorname{ri}D$ 且 $p=v(0)\in\mathbb R$，则 $v$ 为真凸函数，$\operatorname{dom}v=D$，而且在 $D$ 中的每一点都取有限实值。

**证明。** 由假设 $0\in D$，故 $\operatorname{aff}D$ 是线性子空间。若存在 $z\in D$ 使 $v(z)=-\infty$，$z$ 必非零。取足够小的 $\delta>0$ 使 $z'=-\delta z\in D$（由零为相对内部点）。为 $z'$ 固定任一个有限目标的见证 $x'$，并为 $z$ 取序列 $x_j$ 使 $f(x_j)+g(Bx_j+z)\to-\infty$。令 $\theta=\delta/(1+\delta)\in(0,1)$，则 $\theta z+(1-\theta)z'=0$。用 $x=\theta x_j+(1-\theta)x'$ 作为零偏移的候选；凸性给

$$
 \begin{aligned}
 f(x)+g(Bx)
 &\le\theta\big(f(x_j)+g(Bx_j+z)\big)\\
 &\qquad +(1-\theta)\big(f(x')+g(Bx'+z')\big)
       \to-\infty .
 \end{aligned}
$$

这与 $p$ 有限矛盾。因此 $D$ 上全部值有限。

对 $z_1,z_2\in D$、$0<t<1$，取各自有限候选点使目标不超过 $v(z_i)+\epsilon$，同样的凸组合论证给
$v((1-t)z_1+tz_2)\le (1-t)v(z_1)+tv(z_2)+\epsilon$。令 $\epsilon\downarrow0$ 得凸性。域外值为 $+\infty$，这是一个真凸函数。证毕。

这个证明不需要在每个偏移处最优解都取得；小亏损候选便足以从原函数凸性推到值函数凸性。

## 33.3　相对内部存在支撑次梯度

下面证明一个有限维凸分析基本事实，它也解释相对内部条件为何适合本章。

**引理 33.2（相对内部的支撑）。** 若 $w$ 是有限维上的真凸函数，$0\in\operatorname{ri}(\operatorname{dom}w)$，则存在向量 $y$ 满足

$$
 w(z)\ge w(0)+y^{\mathsf T}z
       \qquad(z\in\mathbb R^m).
 \tag{33.4}
$$

**证明。** 令 $M=\operatorname{aff}(\operatorname{dom}w)$，它是线性子空间。若 $M$ 维数零，唯一域点为零，直接取 $y=0$ 即可。否则取 $M$ 的正交单位基 $e_1,\ldots,e_k$。由相对内部条件可选择 $r>0$，使所有 $\pm r e_i$ 都在域内。它们的凸包包含 $M$ 中半径 $r/\sqrt k$ 的球（因为坐标一范数至多 $\sqrt k$ 乘二范数）。由凸性，$w$ 在该球内有有限共同上界，即这些有限顶点值的最大值 $C$。对其内任意 $z$，$-z$ 也在球内，$2w(0)\le w(z)+w(-z)$ 给下界 $w(z)\ge2w(0)-C$。

对任一 $h\in M$，考虑方向导数

$$
 \varphi(h)=\lim_{t\downarrow0}
                   \frac{w(th)-w(0)}t.
$$

对固定 $h$，在零周围的一条线段上 $w$ 有有限值，凸函数割线斜率随 $t>0$ 非降，并被正端点割线从上控制、负端点至零的割线从下控制，所以该极限存在且有限。$\varphi$ 为次线性：正齐次来自重参数化；对 $h,k\in M$，凸性给

$$
 w(t(h+k))\le\frac12 w(2th)+\frac12 w(2tk)
$$

在足够小正 $t$ 时成立，减 $w(0)$ 除以 $t$ 并令 $t\downarrow0$ 即得次可加。由次线性形式的 Hahn–Banach 定理，在 $M$ 上存在实线性泛函 $l$ 被 $\varphi$ 支配。有限维中可写 $l(h)=y^{\mathsf T}h$（取 $y\in M$ 即实现对整个环境空间的扩展）。对于任意 $z\in\operatorname{dom}w$，线段 $[0,z]$ 位于定义域，凸性给
$y^{\mathsf T}z\le\varphi(z)\le w(z)-w(0)$。对域外点 (33.4) 自动成立。证毕。

这就是 $y\in\partial w(0)$。此处支撑来自相对内部的双侧局部有限性，而不是要求整个空间中有一个邻域皆可行。

## 33.4　强 Fenchel 对偶及最优性证书

**定理 33.3（相对内部的 Fenchel–Rockafellar 对偶）。** 若 $p=\inf_x(f(x)+g(Bx))\in\mathbb R$，且

$$
 0\in\operatorname{ri}\big(\operatorname{dom}g
                           -B(\operatorname{dom}f)\big),
 \tag{33.5}
$$

则 (33.3) 存在对偶最大点 $y_*$，并有

$$
 p=d(y_*)=-f^*(-B^{\mathsf T}y_*)-g^*(y_*).
 \tag{33.6}
$$

**证明。** 由引理33.1，$v$ 为真凸函数且零位于其定义域相对内部。由引理33.2，有 $y_*$ 使 $v(z)\ge p+y_*^{\mathsf T}z$。对任意 $x\in\operatorname{dom}f,w\in\operatorname{dom}g$，令 $z=w-Bx$。该 $x$ 是 (33.1) 的候选，故

$$
 f(x)+g(w)\ge v(w-Bx)
     \ge p+y_*^{\mathsf T}(w-Bx).
$$

移项，

$$
  f(x)+y_*^{\mathsf T}Bx+g(w)-y_*^{\mathsf T}w\ge p .
$$

变量 $x,w$ 独立，各自表达式都有至少一个有限值。若某一项的下确界是 $-\infty$，固定另一项的任一有限值即与统一下界 $p$ 矛盾。因此两个下确界均为有限数，分别等于 $-f^*(-B^{\mathsf T}y_*)$ 与 $-g^*(y_*)$。对独立变量分别趋近两个下确界，即得 $d(y_*)\ge p$。配合弱对偶 $d(y_*)\le p$，证明 (33.6)。证毕。

应注意这个定理保证的是对偶最大值取得，而不是自动保证原问题最小值取得。如果原问题另有最优点，次梯度证书可以直接验证最优性。

**推论 33.4（两个凸项的共同支撑证书）。** 在定理33.3条件下，若 $x_*$ 为原可行点，则它是原最优点当且仅当存在 $y$ 满足

$$
 -B^{\mathsf T}y\in\partial f(x_*),
 \qquad y\in\partial g(Bx_*).
 \tag{33.7}
$$

**证明。** 若 $x_*$ 最优，取对偶最大点 $y_*$。Fenchel–Young 的两个非负差在此相加恰为原值减对偶值，即零，故两项分别为零，得到 (33.7)。反过来若 (33.7) 成立，两个次梯度不等式相加时线性项相消：任意原可行 $x$ 都有

$$
 \begin{aligned}
 f(x)+g(Bx)&\ge f(x_*)+g(Bx_*)\\
 &\quad-(B^{\mathsf T}y)^{\mathsf T}(x-x_*)+
         y^{\mathsf T}(Bx-Bx_*)\\
 &=f(x_*)+g(Bx_*).
 \end{aligned}
$$

故 $x_*$ 原最优。这个充分性方向无需相对内部条件；该条件只负责保证最优时证书存在。证毕。

## 33.5　为什么普通内部过强：一个低维仿射例子

令 $n=1,m=2$，$Bx=(x,0)$，$f(x)=x^2/2$，$g(w)=\delta_{\{(1,0)\}}(w)$。原可行点只有 $x=1$，故 $p=1/2$。可行偏移集为

$$
 D=\{(1-x,0):x\in\mathbb R\}=\mathbb R\times\{0\}.
$$

它在 $\mathbb R^2$ 没有普通内部，但在自己的仿射包中原点是相对内部点。因此 (33.5) 成立。共轭为 $f^*(a)=a^2/2$、$g^*(y)=y_1$，所以

$$
 d(y)=-y_1^2/2-y_1=\frac12-\frac12(y_1+1)^2.
$$

任何 $y_1=-1$、任意 $y_2$ 都取得最大值 $1/2$。这也展示了相对内部支撑可能不唯一：垂直于可行偏移子空间的对偶分量不影响配对与目标。下一章将进一步区分零偏移处无间隙和存在支撑两件事，并给出约束资格失效时的反例。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　绝对值的精确对偶。** 取 $f(x)=(x-2)^2/2$、$g(w)=|w|$、$B=1$。核对 (33.5)，计算对偶目标、一个对偶最大点和原最优点。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　相对内部只有一个点。** 取 $f(x)=x^2+1$、$B=0$、$g(w)=\delta_{\{0\}}(w)$。求 $D$、原值与 $v(z)$，说明为什么任意对偶变量都是最大点。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　值函数导数就是一个对偶变量。** 取 $f(x)=(x-3)^2/2$、$B=1$、$g(w)=\delta_{\{0\}}(w)$，求 $v(z)$、其在零处的次梯度与最优对偶变量。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　偏移子空间上的自由乘子。** 对第33.5节的二维偏移例子，直接求 $v(z_1,z_2)$ 与 $\partial v(0)$，并用 (33.7) 核对原最优点。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　原值有限却出现负无穷偏移。** 取二维变量 $(s,u)$、$B(s,u)=s$、$f(s,u)=u+\delta_C(s,u)$，其中 $C=\{(s,u):s>0\}\cup\{(0,u):u\ge0\}$，并令 $g(w)=\delta_{\{0\}}(w)$。验证 $f$ 真凸，求 $D$、$v(0)$ 和其他偏移的值。指出引理33.1中哪个重要假设失败。

</div>

[查看本章题解](SOLUTIONS.md#第三十三章)
