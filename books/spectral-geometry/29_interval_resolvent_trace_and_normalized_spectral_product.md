# 第二十九章　区间的全部振动频率怎样组成一个有限的谱乘积

对区间 Laplace 算子，振动频率和本征函数已经容易计算，但从谱表直接取所有本征值的乘积会发散。是否存在一种不需要先为无穷大指定含义的方式，把整份谱表压缩成一个与正质量参数有关的函数？一个自然做法是只乘加质量前后本征值的比值。为了求出它的准确公式，本章先从微分方程求出预解 Green 核，再把对角线积分化成谱迹，最后对质量参数积分。由此给出一维谱乘积完整的闭式及其适用边界，作为以后区间拼接公式的基础。

## 29.1　带质量的 Dirichlet Green 核

令区间为 $(0,L)$，$L>0$，在两端取 Dirichlet 边界条件。算子 $A_L=-d^2/dx^2$ 的本征值及归一本征函数为
$$
 \lambda_n=\left(\frac{n\pi}{L}\right)^2,\qquad
 \phi_n(x)=\sqrt{\frac2L}\sin\left(\frac{n\pi x}{L}\right),
 \qquad n\ge1.
 \tag{29.1}
$$
对质量 $\mu>0$ 记 $k=\sqrt\mu$。预解算子 $R_L(\mu)=(A_L+\mu I)^{-1}$ 将外力 $f$ 映到满足
$$
 -u''+\mu u=f,\qquad u(0)=u(L)=0
 \tag{29.2}
$$
的唯一解。

**命题 29.1（区间预解核）。** 令 $x_<:=\min(x,y)$，$x_>:=\max(x,y)$，则
$$
 G_{L,\mu}(x,y)=
 \frac{\sinh(kx_<)\sinh(k(L-x_>))}
      {k\sinh(kL)}
 \tag{29.3}
$$
是预解的积分核，即 $R_L(\mu)f(x)=\int_0^L G_{L,\mu}(x,y)f(y)dy$。

**证明。** 对固定 $y\in(0,L)$，(29.3) 在 $x<y$ 与 $x>y$ 分别满足齐次方程 $-G''+\mu G=0$，并在相应端点为零。两侧在 $x=y$ 取同一个值。对 $x$ 求导，其右导数减左导数为
$$
 -\frac{\sinh(ky)\cosh(k(L-y))+
       \cosh(ky)\sinh(k(L-y))}{\sinh(kL)}
 =-1 .
$$
因此在分布意义下 $(-\partial_x^2+\mu)G(x,y)=\delta_y(x)$。对连续外力积分得到解 (29.2) 的函数。齐次问题的解唯一，因为以解本身作积分测试，有
$$
     \int_0^L(|u'|^2+\mu|u|^2)\,dx=0
$$
只能推出 $u=0$。连续函数在 $L^2$ 中稠密，连续 Green 核也定义有界 $L^2$ 积分算子，故核表示推广到任意 $f\in L^2(0,L)$。

在 $\mu=0$ 时，公式的连续极限为
$$
 G_{L,0}(x,y)=\frac{x_<(L-x_>)}{L},
$$
同样可由分段线性解及导数跳跃 $-1$ 验证。这里允许 $\mu=0$ 是因为 Dirichlet 算子的首特征值严格为正。

## 29.2　为什么核的对角线积分就是谱迹

区间的一维性质很重要：由 (29.1)，$\sum_{n=1}^\infty1/\lambda_n$ 收敛，因而预解算子为迹类。它的谱迹是
$$
 T_L(\mu)=\operatorname{Tr}R_L(\mu)
         =\sum_{n=1}^\infty\frac1{\lambda_n+\mu}.
 \tag{29.4}
$$

**定理 29.2（精确迹公式）。** 对 $\mu=k^2>0$，
$$
     T_L(\mu)=\frac{L}{2k}\coth(kL)-\frac1{2k^2}.
 \tag{29.5}
$$
在 $\mu=0$ 时有 $T_L(0)=L^2/6$。

**证明。** 由归一正弦系的完备性和本征分解，预解的谱核为
$$
 K(x,y)=\sum_{n=1}^\infty
      \frac{\phi_n(x)\phi_n(y)}{\lambda_n+\mu}.
$$
因为 $\sup_x|\phi_n(x)|\le\sqrt{2/L}$，每项绝对值有一致上界 $2/(L\lambda_n)$，其和收敛，故这给出连续核且级数一致绝对收敛。逐项积分可看出该核与命题29.1 的预解算子相同。两个连续核表示同一个 $L^2$ 积分算子，它们相等：其差为零算子，例如固定 $x$ 后对任意连续 $f$ 所得积分均为零（关于 $x$ 连续的函数若几乎处处为零，则处处为零），由连续核可取其共轭自身为测试函数得到差为零。因此 $K=G_{L,\mu}$。在对角线上逐项积分，利用每个本征函数归一，得
$$
 T_L(\mu)=\int_0^L G_{L,\mu}(x,x)\,dx .
$$
将 (29.3) 的对角线代入，利用双曲函数乘积公式，
$$
 \begin{aligned}
 T_L(\mu)
 &=\frac1{k\sinh(kL)}
       \int_0^L\sinh(kx)\sinh(k(L-x))\,dx\\
 &=\frac1{2k\sinh(kL)}
    \int_0^L\bigl(\cosh(kL)-\cosh(k(2x-L))\bigr)dx\\
 &=\frac{L\cosh(kL)-k^{-1}\sinh(kL)}
         {2k\sinh(kL)} .
 \end{aligned}
$$
这就是 (29.5)。对于 $\mu=0$，可用连续极限核直接算
$$
 T_L(0)=\int_0^L\frac{x(L-x)}L\,dx=\frac{L^2}{6}.
$$
级数的同样极限由 $\sum1/\lambda_n<\infty$ 确保。

于是区间上全部倒频率平方之和被微分方程准确计算。例如对 $L=\pi$，谱值为 $n^2$，得到 $\sum_{n\ge1}1/n^2=\pi^2/6$。这里没有对一个随维数变化的一般谱系任意求对角线；核的一致绝对收敛是将微分核与迹联系起来的关键步骤。

## 29.3　归一化的无穷谱乘积

定义 Dirichlet 区间的归一化谱乘积
$$
 \Delta_L(\mu)=\prod_{n=1}^\infty
                  \left(1+\frac{\mu}{\lambda_n}\right),
 \qquad \mu\ge0.
 \tag{29.6}
$$
它不是无穷多个 $\lambda_n+\mu$ 的裸乘积，而是加质量前后每项谱值的比。由于 $0\le\log(1+\mu/\lambda_n)\le\mu/\lambda_n$，对固定有限 $\mu$，对数级数绝对收敛，$\Delta_L$ 为有限正数且 $\Delta_L(0)=1$。只在此明确归一意义下，可以把它看成 $I+\mu A_L^{-1}$ 的 Fredholm 行列式。

**定理 29.3（区间归一化谱乘积）。** 对 $\mu=k^2>0$，
$$
 \Delta_L(\mu)=\frac{\sinh(kL)}{kL}.
 \tag{29.7}
$$
在 $\mu=0$ 时由连续极限取一。

**证明。** 在任一有限 $\mu$ 区间上，$\log(1+\mu/\lambda_n)$ 的导数为 $1/(\lambda_n+\mu)$，其一致上界为 $1/\lambda_n$，级数收敛。所以可逐项微分，得到
$$
 \frac{d}{d\mu}\log\Delta_L(\mu)=T_L(\mu).
 \tag{29.8}
$$
另一方面，由 $d k/d\mu=1/(2k)$，
$$
 \frac{d}{d\mu}\log\frac{\sinh(kL)}{kL}
   =\frac L{2k}\coth(kL)-\frac1{2k^2}.
$$
由定理29.2，两个对数的导数相等，所以两者只差一个常数。取 $\mu\downarrow0$，无穷积的对数由 $\mu\sum1/\lambda_n\to0$ 控制，双曲函数的比也趋一，故对数差的常数为零。这就得到 (29.7)。

这个公式还可理解为求解一个初值问题。令 $y$ 满足 $-y''+\mu y=0,\ y(0)=0,\ y'(0)=1$。计算得 $y(L)=\sinh(kL)/k$，而 $\mu=0$ 时末端值为 $L$。二者的比恰为 (29.7)。我们已经从精确谱迹证明该等式，不必把一般初值问题与无穷行列式的关系预设为定理。

## 29.4　零模必须单独处理

如果改为两端 Neumann 边界条件，同一区间的正本征值仍为 (29.1)，但额外有一个本征值零，常值函数为相应模态。此时对 $\mu>0$，
$$
 \operatorname{Tr}(A_L^N+\mu I)^{-1}
  =\frac1\mu+T_L(\mu)
  =\frac{L}{2k}\coth(kL)+\frac1{2k^2}.
 \tag{29.9}
$$
直接把全部 Neumann 谱代入 (29.6) 的归一公式是不允许的，因为零模会出现除以零。正确的两个常用选择是：限制到平均值为零的子空间，其归一化谱乘积就等于 $\Delta_L$；或者取两个正质量 $\mu,\nu>0$，定义带上零模的相对乘积
$$
 \frac{\mu}{\nu}
   \prod_{n\ge1}\frac{\lambda_n+\mu}{\lambda_n+\nu}
 =\frac{\mu}{\nu}\frac{\Delta_L(\mu)}{\Delta_L(\nu)}.
 \tag{29.10}
$$
前面的额外因子 $\mu/\nu$ 正好对应原来零值的模态，不应丢掉。两者都和正质量预解的迹一致，但所选归一化对象不同。当一般谱系有零模时，这种区别比直接套用一条谱行列式公式更重要。

## 29.5　习题

<div data-mb-exercise="ch29-ex01">

**29.1** 由 (29.3) 在 $\mu\downarrow0$ 的展开，求零质量的 Green 核，并直接积分其对角线，核对 $T_L(0)$。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2** 对 $L=\pi,\ \mu=1$，计算 $\sum_{n\ge1}(n^2+1)^{-1}$ 及 $\prod_{n\ge1}(1+1/n^2)$。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3** 证明对 $L$ 固定、$\mu\to\infty$，$\log\Delta_L(\mu)=L\sqrt\mu-\log(2L\sqrt\mu)+o(1)$，并从 (29.5) 求 $T_L(\mu)$ 的首项。

</div>

<div data-mb-exercise="ch29-ex04">

**29.4** 利用长度缩放证明 $\Delta_{bL}(\mu)=\Delta_L(b^2\mu)$ 及 $T_{bL}(\mu)=b^2T_L(b^2\mu)$（$b>0$）。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5** 当 $L=1$ 时，计算 Neumann 全谱从质量 $\nu=1$ 到 $\mu=4$ 的相对谱乘积，并求其对数对 $\mu$ 的导数在 $\mu=4$ 处的值。

</div>

[查看习题解答](SOLUTIONS.md#第二十九章)
