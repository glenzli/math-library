# 第五十九章　一维 Bratu 方程的精确折叠与线性化符号

上一章的抛物线上解给出了指数型半线性边值问题在小参数下存在弱解的充分条件。但它没有告诉我们真正的临界参数在哪里，也没有区分低幅度解和高幅度解。在一维，可以借常微分方程的能量和对称性把整个边值问题化成一个实参数函数：这个函数先增加再减少，于是同一个方程参数有时对应两个不同的解。更进一步，沿着解族对内部参数求导，就能读出线性化主特征值何时为正、何时为负。这是一个可以完全核对的非线性分支折叠例子。

## 59.1 全部正参数解的解析表达式

研究
$$
 -u''=\lambda e^u\quad(-1<x<1),\qquad
 u(-1)=u(1)=0,\qquad \lambda>0.
$$
常称这一边值问题为一维 Bratu 方程。若弱解属于 $H^1_0(-1,1)$，在一维有连续有界代表，因而右端连续。由弱导数积分可得 $u\in C^2[-1,1]$，故以下经典求解也覆盖这种弱解。

**定理 59.1（所有解及参数方程）**　全部解均可唯一用内部参数 $\beta>0$ 写成
$$
 u_\beta(x)=2\log\frac{\cosh\beta}{\cosh(\beta x)},
 \qquad
 \lambda=\Lambda(\beta)=\frac{2\beta^2}{\cosh^2\beta}.
$$

**证明。** 原方程给出 $u''<0$，所以严格凹，两个端点为零使内部严格正。$u'$ 严格递减，且由中值定理在某个 $x_0\in(-1,1)$ 处为零，这点为唯一极大点。置 $U=u(x_0)>0$，$b=\sqrt{\lambda e^U/2}>0$。函数
$$
 v(x)=U-2\log\cosh(b(x-x_0))
$$
满足 $v(x_0)=U$、$v'(x_0)=0$，并且
$$
 -v''=2b^2\operatorname{sech}^2(b(x-x_0))
      =\lambda e^v.
$$
常微分方程初值唯一性保证 $u=v$，因为两者同初值且在整个所考察区间存在。两端点值为零，得到
$$
 \cosh(b(1-x_0))=\cosh(b(1+x_0)).
$$
两边的自变量均为正，$\cosh$ 在正轴严格递增，故 $x_0=0$。再由边界值得 $U=2\log\cosh b$，代入 $b^2=\lambda e^U/2$，置 $\beta=b$，即得公式。反之，对于任一 $\beta>0$，直接求二阶导并代入给出的 $\Lambda(\beta)$ 可验证方程和边界值均满足。唯一内部参数由 $\beta^2=\lambda e^{u(0)}/2$ 确定。证毕。

因此通常的半线性偏微分方程存在条件，在这里化成单变量函数的值域和纤维个数。

## 59.2 折叠阈值及解的点态顺序

**定理 59.2（精确存在区间与分支计数）**　存在唯一 $\beta_*>0$ 使
$$
 \beta_*\tanh\beta_*=1.
$$
令 $\lambda_*=\Lambda(\beta_*)$。那么 $0<\lambda<\lambda_*$ 时恰有两个解，$\lambda=\lambda_*$ 时恰有一个，$\lambda>\lambda_*$ 时无解。

**证明。** 微分参数函数，
$$
 \Lambda'(\beta)=4\beta\,\operatorname{sech}^2\beta
      (1-\beta\tanh\beta).
$$
函数 $\beta\tanh\beta$ 在正轴严格增加，因为其导数为 $\tanh\beta+\beta\operatorname{sech}^2\beta>0$；它从零趋于无穷，故恰一次等于一。于是 $\Lambda$ 在 $\beta_*$ 前严格增加、以后严格减少。且
$$
 \lim_{\beta\downarrow0}\Lambda(\beta)=0,\qquad
 \lim_{\beta\to\infty}\Lambda(\beta)=0.
$$
由连续性，正参数小于最大值时在两个区间分别恰有一个原像，达到最大值时恰在临界点，超过最大值则无原像。由定理 59.1 的完整参数化，得到所述解的个数。证毕。

两条分支还具有严格的点态顺序。对每个内部点，
$$
 w_\beta(x):=\partial_\beta u_\beta(x)
 =2\big(\tanh\beta-x\tanh(\beta x)\big)>0
 \qquad(|x|<1),
$$
因为 $x\tanh(\beta x)=|x|\tanh(\beta|x|)$ 小于 $\tanh\beta$。所以当同一参数值对应 $\beta_1<\beta_*<\beta_2$ 时，$u_{\beta_1}<u_{\beta_2}$ 在内部严格成立。低幅度分支就是这两个解中点态意义下较小的那个。

由临界条件还有简洁公式
$$
 \lambda_*=2\beta_*^2(1-\tanh^2\beta_*)=2(\beta_*^2-1).
$$
这是一条隐式实方程所提供的精确阈值，而不是某个试探上解的保守界。

## 59.3 线性化主特征值的符号

沿着参数族的每个解，对固定参数的方程作线性化，得到一维 Dirichlet 算子
$$
 L_\beta h=-h''-\Lambda(\beta)e^{u_\beta}h .
$$
其主特征值为 Rayleigh 商的极小值
$$
 \nu_1(\beta)=\min_{h\in H^1_0,\ \|h\|_2=1}
   \left(\int_{-1}^1|h'|^2
      -\int_{-1}^1\Lambda(\beta)e^{u_\beta}h^2\right).
$$
这里势函数连续有界，最小列的导数范数有界，由弱紧性与 $H^1_0$ 到 $L^2$ 的紧嵌入得极小值可取。极小值的一阶变分是相应特征方程。取极小函数的绝对值不改变 Rayleigh 商，可选择非负极小函数 $\varphi_1$；它满足线性常微分方程且二次连续可微。若在内部某点为零，其非负性使导数在该点为零，线性初值唯一性就会推出恒为零，与范数一相矛盾。因此 $\varphi_1(x)>0$ 于内部。

**定理 59.3（主特征值在折叠处换号）**
$$
 \operatorname{sign}\nu_1(\beta)
 =\operatorname{sign}\Lambda'(\beta).
$$
特别地，在较小 $\beta$ 的分支上主特征值严格正，在较大分支上严格负，临界点处为零。

**证明。** 在显式参数族的方程 $-u_\beta''=\Lambda(\beta)e^{u_\beta}$ 中对 $\beta$ 微分，得到
$$
 L_\beta w_\beta=\Lambda'(\beta)e^{u_\beta}.
$$
这里 $w_\beta=\partial_\beta u_\beta$ 在两个端点为零，且上一节已证内部严格正。将此式乘以正特征函数 $\varphi_1$ 积分，两次分部积分（两函数均为零边界）给出
$$
 \nu_1(\beta)\int_{-1}^1\varphi_1 w_\beta
 =\Lambda'(\beta)\int_{-1}^1\varphi_1 e^{u_\beta}.
$$
左右两个积分严格正，故 $\nu_1(\beta)$ 和 $\Lambda'(\beta)$ 符号相同，包括两者同时为零的情形。证毕。

这个结论还说明线性化二次型在低幅度分支上对非零方向严格为正，而高幅度分支存在负方向；临界处的 $w_{\beta_*}$ 给出一个非零零特征函数。这是固定参数线性化的变分结论，不需要也没有在这里宣称相应非线性时间演化的整体稳定性。

## 59.4 小参数一侧与线性问题的衔接

对于 $\beta\to0$ 的分支，$\cosh\beta=1+\beta^2/2+O(\beta^4)$，故
$$
 \Lambda(\beta)=2\beta^2+O(\beta^4),
 \qquad u_\beta(x)=\beta^2(1-x^2)+O(\beta^4).
$$
第二个余项对 $x\in[-1,1]$ 一致，因为 $|\beta x|\le\beta$。因此在低幅度分支的 $\lambda\downarrow0$ 情形，
$$
 \frac{u_\beta(x)}{\lambda}\longrightarrow\frac{1-x^2}{2}
$$
一致成立。右侧恰是 $-v''=1,\ v(\pm1)=0$ 的唯一解。这给出非线性小参数分支与普通线性 Dirichlet 问题之间的精确联系；另一个分支在 $\lambda\downarrow0$ 时 $\beta\to\infty$，最大幅度 $2\log\cosh\beta$ 反而趋于无穷。

## 习题

<div data-mb-exercise="ch59-ex01">

**59.1** 对任意 $\beta>0$，直接计算 $u_\beta'$、$u_\beta''$，并用 $\Lambda(\beta)$ 验证原方程和边界条件。

</div>

<div data-mb-exercise="ch59-ex02">

**59.2** 证明 $\Lambda'(\beta)$ 的符号只由 $1-\beta\tanh\beta$ 决定，并说明其在正轴上恰发生一次符号改变。

</div>

<div data-mb-exercise="ch59-ex03">

**59.3** 利用 $\log\cosh t=t^2/2+O(t^4)$，证明低幅度分支有 $u_\beta(x)/\Lambda(\beta)\to(1-x^2)/2$，且收敛关于 $x$ 一致。

</div>

<div data-mb-exercise="ch59-ex04">

**59.4** 验证 $w_\beta=\partial_\beta u_\beta$ 在 $(-1,1)$ 内严格为正、端点为零，并说明在 $\beta=\beta_*$ 时它为何成为一个非零的零特征函数。

</div>

<div data-mb-exercise="ch59-ex05">

**59.5** 证明 $1<\beta_*<3/2$，并利用临界条件给出 $\lambda_*$ 的相应上下界。再证明上一章抛物线上解得到的阈值 $2/e$ 严格小于 $\lambda_*$，可直接在 $\beta=1$ 处比较。

</div>

[本章习题解答](SOLUTIONS.md#第五十九章)
