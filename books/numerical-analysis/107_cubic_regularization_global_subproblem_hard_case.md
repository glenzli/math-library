# 第一百零七章 三次正则化二次模型的全局解与负曲率下降

前两章信赖域显式限制二次模型的搜索半径。另一种方式是在目标中加入随步长立方增长的惩罚，使局部模型即使具有负特征值也必有全局最小点。本章刻画三次正则化子问题的全局解，推导与信赖域相似但耦合长度与乘子的谱方程，并获得下一章复杂度分析所需的下降证书。

## 107.1 全局最优性判据

设 $g\in\mathbb R^d$，$B$ 实对称，$\sigma>0$，考虑无约束模型
$$
m(p)=g^Tp+\tfrac12 p^TBp+\frac{\sigma}{3}\|p\|^3.
$$
当 $\|p\|\to\infty$，三次正项压倒一次和二次项，因此 $m$ 强制增长且连续，存在全局最小点。称 $p$ 满足三次模型的全局证书，若
$$
\boxed{(B+\lambda I)p=-g,\quad \lambda=\sigma\|p\|,\quad B+\lambda I\succeq0.}
$$
这与第105章信赖域乘子不同：此处 $\lambda$ 不来自外加半径约束，而由实际步长决定。

先证必要性。模型的一阶导数为 $g+Bp+\sigma\|p\|p$，在 $p=0$ 同样连续且该三次项的一阶导数为零。因此任一全局最小点满足驻点关系。若 $p=0$，则 $g=0$，由二阶必要条件得 $B\succeq0$（$\|p\|^3$ 在零点具有零二阶导数）。若 $p\ne0$，选单位向量 $v$ 满足 $p^Tv\ne0$，取反射点 $q=p-2(p^Tv)v$。两步范数相等，三次项相消，用驻点关系可得
$$
m(q)-m(p)=\tfrac12(q-p)^T(B+\lambda I)(q-p)
=2(p^Tv)^2v^T(B+\lambda I)v .
$$
由极小性该式非负，故 $B+\lambda I$ 在不垂直 $p$ 的方向上二次型非负，再由连续性推广至全体方向。

为证充分性，设 $p$ 满足证书，记 $r=\|p\|,t=\|q\|$。对任一 $q$ 展开并代入 $g=-(B+\lambda I)p$：
$$
\begin{aligned}
m(q)-m(p)
&=\tfrac12(q-p)^T(B+\lambda I)(q-p)
+\sigma\left(\frac{t^3-r^3}{3}-\frac{r(t^2-r^2)}2\right)\\
&=\tfrac12(q-p)^T(B+\lambda I)(q-p)
+\frac{\sigma}{6}(t-r)^2(2t+r)\ge0.
\end{aligned}
$$
因此证书充分；若 $B+\lambda I\succ0$ 则全局解唯一。该配方也说明单独的驻点条件并不足以确定全局最优步。

## 107.2 谱方程与困难情形

令 $B=U\operatorname{diag}(\theta_i)U^T$、$\theta_1=\min_i\theta_i$、$b=U^Tg$，并置下端 $\lambda_0=\max(0,-\theta_1)$。若 $\lambda>\lambda_0$，则移位矩阵正定，其驻点向量
$$
p(\lambda)=-U\left(\frac{b_i}{\theta_i+\lambda}\right)_i,\qquad
\psi(\lambda)=\|p(\lambda)\|.
$$
所需乘子解的是
$$
\psi(\lambda)=\lambda/\sigma.
$$
如果 $g\ne0$，$\psi$ 在该开区间严格递减到零（平方导数为 $-2\sum_i b_i^2/(\theta_i+\lambda)^3$），而右侧严格递增到无穷。若下端极限 $\lim_{\lambda\downarrow\lambda_0}\psi(\lambda)>\lambda_0/\sigma$，便恰有一根 $\lambda>\lambda_0$，给唯一全局解。求根可使用单调括区间；例如取足够大 $\lambda$ 使 $\|g\|/(\theta_1+\lambda)<\lambda/\sigma$ 便确定上端。

若 $A=B+\lambda_0I$ 有零空间且 $g$ 在零空间上有非零分量，下端极限无穷，归入上述情形。其余情况 $g\in\operatorname{ran}A$，令最小范数解 $p_0=-A^\dagger g$（若 $A$ 可逆就是普通逆）。若 $\|p_0\|\le\lambda_0/\sigma$ 且 $\lambda_0>0$，则 $A$ 必有零空间，可取
$$
p=p_0+z,\qquad z\in\ker A,\quad
\|z\|^2=(\lambda_0/\sigma)^2-\|p_0\|^2 .
$$
由于正交性，$\|p\|=\lambda_0/\sigma$，移位矩阵半正定且驻点关系满足，故为全局解。这里需要的负曲率方向可能与梯度无关，这与第105章困难情形相似，但补足长度由 $\lambda_0/\sigma$ 而非预先指定半径决定。若 $\lambda_0=0$ 且下端范数也为零，那么 $p=0$、$g=0$ 且 $B\succeq0$。对于 $g=0$ 的其他情形直接处理：若 $\theta_1<0$，沿最小特征空间的任意单位方向取长度 $-\theta_1/\sigma$，恰满足全局证书。

例如 $B=\operatorname{diag}(-2,1)$、$g=(0,1)^T$、$\sigma=2$，$\lambda_0=2$、$p_0=(0,-1/3)^T$，目标长度为一。故两解为 $(\pm2\sqrt2/3,-1/3)^T$，模型值为 $-7/6+2/3=-1/2$。若仅从梯度方向探索则无法发现这两个全局解。

## 107.3 预测减少的三次证书

令 $p$ 为全局解，$r=\|p\|,\lambda=\sigma r$。由驻点关系，
$$
\begin{aligned}
-m(p)
&=p^T(B+\lambda I)p-\tfrac12p^TBp-\tfrac{\sigma}{3}r^3\\
&=\tfrac12p^T(B+\lambda I)p+\tfrac{\sigma}{6}r^3
\ge \frac{\sigma}{6}r^3.
\end{aligned}
$$
因此只要 $p\ne0$ 预测减少严格正。常数 $1/6$ 可达：取 $g=0$ 和负特征值方向，$B+\lambda I$ 在该方向为零，则第一项消失。

这个界还直接识别了负曲率的贡献。若 $B$ 的最小特征值为 $-\nu<0$，由半正定证书 $\sigma r\ge\nu$，因此
$$
-m(p)\ge \nu^3/(6\sigma^2).
$$
若没有求精确全局解，仍可用这一方向构造比较步：取最小特征向量 $v$ 并选择其符号使 $g^Tv\le0$，则令 $q=(\nu/\sigma)v$，有
$$
m(q)\le -\tfrac12\nu(\nu/\sigma)^2+\tfrac\sigma3(\nu/\sigma)^3
=-\nu^3/(6\sigma^2).
$$
这一比较说明即使 $g=0$，负曲率也能产生下降。与只要求一阶 Cauchy 下降的信赖域迭代不同，三次全局证书还能用于二阶驻点复杂度。

## 107.4 一维显式公式与非凸性

在一维令 $B=b$ 为实数，若 $g\ne0$，仅考虑与 $g$ 符号相反的 $p$（对固定绝对值这是一次项最小的选择）。令 $p=-\operatorname{sgn}(g)r$、$r>0$，驻点关系化为 $\sigma r^2+br=|g|$。唯一正根为
$$
r=\frac{-b+\sqrt{b^2+4\sigma|g|}}{2\sigma},
$$
并且 $b+\sigma r=(b+\sqrt{b^2+4\sigma|g|})/2>0$，故是唯一全局解。若 $g=0$，$b\ge0$ 时零步唯一；$b<0$ 时两全局解 $p=\pm(-b/\sigma)$，两者等价。这里尽管 $m$ 在某些区域非凸，完整全局判据依然能够将局部驻点与全局解区分开。

## 习题

<div data-mb-exercise="ch107-ex01">

用反射点证明三次正则化模型全局解的半正定必要条件，再通过配方证明全局证书充分性。

</div>
<div data-mb-exercise="ch107-ex02">

推导谱方程 $\psi(\lambda)=\lambda/\sigma$，说明严格大于下端的解何时存在，以及零空间补足何时出现。

</div>
<div data-mb-exercise="ch107-ex03">

求解本章二维困难情形的全局步及模型值；另令 $g=0$、$B$ 仍有负最小特征值，说明如何得到全局步。

</div>
<div data-mb-exercise="ch107-ex04">

证明三次预测减少证书和负曲率下降量，说明 $1/6$ 常数何时确切达到。

</div>
<div data-mb-exercise="ch107-ex05">

求一维模型的全局最小点并验证半正定证书。计算 $g=1,b=-1,\sigma=1$ 的显式步。

</div>

[本章习题解答](SOLUTIONS.md#第一百零七章)
