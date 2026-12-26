# 第二章　总和与份额独立时，原密度是什么形状

把两份正的随机量合在一起，可以同时记录总量和第一份所占的比例。若知道总量很大，是否会改变对这份比例的判断？两个同速率的 Gamma 变量有一个特别的性质，总量与份额独立。本章从观察到这种独立性出发，证明在一类光滑密度下，原变量只能有这种 Gamma 形式。

## 2.1　从原来的两个读数换成总和与份额

设 $X,Y$ 是独立正随机变量，有定义在 $(0,\infty)$ 上且处处为正的 $C^2$ 密度 $f,g$。记
$$
S=X+Y,\qquad U=\frac{X}{X+Y}.
$$
变换的逆为 $x=su,\ y=s(1-u)$，其中 $s>0,0<u<1$。逆变换的 Jacobian 矩阵和绝对行列式分别为
$$
\begin{pmatrix}u&s\\1-u&-s\end{pmatrix},
\qquad s.
$$
所以 $(S,U)$ 的联合密度为
$$
H(s,u)=s f(su)g(s(1-u)).
\tag{2.1}
$$
它在这个开区域内处处为正且为 $C^2$。Gamma 分布在本章用形状 $\alpha>0$ 和速率 $\lambda>0$ 参数化，其密度在 $x>0$ 上为
$$
\frac{\lambda^\alpha}{\Gamma(\alpha)}x^{\alpha-1}e^{-\lambda x}.
$$

## 2.2　把密度几乎处处分解升级为逐点恒等式

**定理 2.1（正光滑密度下的 Lukacs 刻画）。** 在上述条件下，$S,U$ 独立，当且仅当存在 $\alpha,\beta,\lambda>0$，使
$$
X\sim\operatorname{Gamma}(\alpha,\lambda),\qquad
Y\sim\operatorname{Gamma}(\beta,\lambda).
$$
此时 $S$ 服从 $\operatorname{Gamma}(\alpha+\beta,\lambda)$，$U$ 服从 $\operatorname{Beta}(\alpha,\beta)$。

**证明。** 假定 $S,U$ 独立。它们的联合密度等于边际密度的乘积几乎处处。设这两个边际密度为 $a(s),b(u)$，可取为几乎处处有限，则 $H(s,u)=a(s)b(u)$ 在乘积区域内几乎处处成立。因而
$$
H(s,u)H(s',u')=H(s,u')H(s',u)
\tag{2.2}
$$
对几乎每个四元组 $(s,s',u,u')$ 成立。具体来说，四个二元组都避开原来的零测例外时，代入 $a,b$ 即得等式。按 Fubini 定理，任何一个二元组落入例外所对应的四元组集合也是零测集，可以先把自由的两个坐标限制在有界区域，再取可数并。

等式两边连续。若它在某组内点破裂，该点附近的开集上仍破裂，而开集有正测度，故（2.2）实际处处成立。固定一个内点 $(s_0,u_0)$，由 $H(s_0,u_0)>0$，将（2.2）除以这个值，得到
$$
H(s,u)=H(s,u_0)\frac{H(s_0,u)}{H(s_0,u_0)} .
\tag{2.3}
$$
于是可以用两个处处为正的 $C^2$ 函数分解联合密度。这个步骤从 $H$ 本身构造因子，不需要对最初选取的边际密度求导。

写 $F(x)=\log f(x)$、$G(y)=\log g(y)$。由（2.3），$\log H$ 是仅依赖 $s$ 的项和仅依赖 $u$ 的项之和，故 $\partial_s\partial_u\log H=0$。对（2.1）的对数先求 $\partial_u$，得 $s F'(su)-s G'(s(1-u))$，再求 $\partial_s$，便得到
$$
F'(x)+xF''(x)=G'(y)+yG''(y),\qquad x=su,\quad y=s(1-u).
\tag{2.4}
$$
每对 $x,y>0$ 都对应一个这样的 $(s,u)$，所以两边各自等于同一常数 $c$。左端是 $(xF'(x))'$，右端是 $(yG'(y))'$。积分得到 $xF'(x)=cx+a_0$、$yG'(y)=cy+b_0$。分别除以 $x,y$ 后再积分，得到
$$
F(x)=cx+a_0\log x+d_1,\qquad
G(y)=cy+b_0\log y+d_2
\tag{2.5}
$$
对实常数 $a_0,b_0,d_1,d_2$ 成立。

指数化以后，$f(x)$ 正比于 $x^{a_0}e^{cx}$，$g(y)$ 正比于 $y^{b_0}e^{cy}$。要在零点附近可积，必须有 $a_0,b_0>-1$，因为相应指数因子在那里有正的上下界。若 $c>0$，无穷远的指数增长使密度不可积。若 $c=0$，已经得到的 $a_0,b_0>-1$ 也使幂函数在无穷远不可积。故 $c<0$。取 $\lambda=-c,\alpha=a_0+1,\beta=b_0+1$，再由 Gamma 积分归一化，得到所述密度。

反向是 Gamma 密度的比例分解。将两条同速率 Gamma 密度代入（2.1），得到一个 Gamma 项 $s^{\alpha+\beta-1}e^{-\lambda s}$ 乘一个 Beta 项 $u^{\alpha-1}(1-u)^{\beta-1}$，乘子是归一化常数。分别归一化就给出所述边际与独立性。[Gamma 总量及 Dirichlet 比例的前向应用](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/bayesian-statistics/57_bayesian_bootstrap_dirichlet_weights_and_small_prior_mass.md#L21)

## 2.3　共同速率怎样让总量从比例密度中消失

若两个变量的速率分别为 $\lambda_X,\lambda_Y$，换元后的指数因子为
$$
\exp\bigl(-s[\lambda_Y+(\lambda_X-\lambda_Y)u]\bigr).
$$
速率一致时，指数因子只含总量 $s$，比例的两端幂函数就可以单独归一化。速率不一致时，指数项将 $s$ 和 $u$ 联系起来。

**例题 2.2（相同形状、不同速率）。** 令 $X,Y$ 独立，分别为速率 $2$ 和速率 $1$ 的指数变量。给定 $S=s>0$，从（2.1）在 $0<u<1$ 上归一化即可得到条件密度
$$
\frac{s e^{-su}}{1-e^{-s}}.
$$
因此 $\mathbb P(U\le1/2\mid S=s)=1/(1+e^{-s/2})$。总量越大，这个概率越高。这里第一份的速率较大，判断第一份是否不足一半时，观察到的总量确实提供了信息。

定理 2.1 用到了全正半轴上处处正的 $C^2$ 密度，证明中的取对数、求导及（2.4）让 $x,y$ 遍历所有正值都依赖这些条件。若密度的支持范围改变，换元后的支持也可能耦合总和与比例。

## 习题

<div data-mb-exercise="independence-02-gamma-beta">

**练习 2.1。** 设 $X,Y$ 独立，分别为形状 $2$、$3$，速率均为 $4$ 的 Gamma 随机变量。求 $S,U$ 的分布、$U$ 的密度及 $\mathbb P(U\le1/2)$。

</div>

<div data-mb-exercise="independence-02-unequal-rate">

**练习 2.2。** 令 $X,Y$ 是独立指数变量，速率分别为 $3$ 和 $1$。从（2.1）求给定 $S=s$ 时 $U$ 的密度，计算 $\mathbb P(U\le1/2\mid S=s)$ 并判断独立性。

</div>

<div data-mb-exercise="independence-02-support">

**练习 2.3。** 设 $X,Y$ 独立且都在 $(0,1)$ 上均匀。分别在 $0<s<1$ 与 $1<s<2$ 写出给定 $S=s$ 时 $U$ 的可取区间和条件分布。比较 $s=1/2$ 与 $s=3/2$ 时 $\mathbb P(U\le1/4\mid S=s)$。

</div>

<div data-mb-exercise="independence-02-scaling">

**练习 2.4。** 设 $X,Y$ 独立且各为 Gamma 分布，速率分别为 $\lambda_X,\lambda_Y$。对 $a,b>0$，给出 $aX+bY$ 与 $aX/(aX+bY)$ 独立的充要条件。若 $\lambda_X=4,\lambda_Y=6,a=2$，求满足条件的 $b$。

</div>

<div data-mb-exercise="independence-02-odds">

**练习 2.5。** 在定理 2.1 的正密度设置中，令 $V=X/Y$。证明 $V$ 与 $S$ 独立当且仅当 $U$ 与 $S$ 独立。在这个条件下，求 $V$ 的密度，用两个 Gamma 形状参数表示。

</div>
