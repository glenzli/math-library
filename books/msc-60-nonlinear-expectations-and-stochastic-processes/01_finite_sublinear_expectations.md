# 第一章　哪些概率律能共同给出一个上期望

一次检测可能读出 $0$ 或 $1$。仪器校准只告诉我们，读出 $1$ 的概率在 $1/4$ 与 $3/4$ 之间。如果记录读数本身，最大的平均值是 $3/4$。如果记录读数的相反数，最大的平均值却是 $-1/4$，因为这一次取最大值时应选另一个端点。只记录这类上界，会产生一个怎样的运算？反过来，知道每个随机变量的上界，能否找回与这些上界相容的概率律？

## 1.1　从最不利的平均到次线性

固定非空有限样本空间 $\Omega=\{\omega_1,\ldots,\omega_m\}$。以 $V=\mathbb R^\Omega$ 表示全体实值随机变量，采用逐点序，常数 $c$ 视为每个状态都取值 $c$ 的向量。令

$$
\Delta_\Omega=\{p\in\mathbb R^m:p_i\ge0,\ \textstyle\sum_i p_i=1\},
\qquad E_p[f]=\sum_i p_i f(\omega_i).
$$

**定义 1.1（有限样本上的次线性期望）。** 有限实值泛函 $\mathcal U\colon V\to\mathbb R$ 若满足以下条件，称为次线性期望：

- $f\le g$ 时 $\mathcal U(f)\le\mathcal U(g)$。
- 对每个常数 $c$，$\mathcal U(c)=c$。
- $\mathcal U(f+g)\le\mathcal U(f)+\mathcal U(g)$。
- 对每个 $t\ge0$，$\mathcal U(tf)=t\mathcal U(f)$。

相应的下期望记为 $\mathcal L(f)=-\mathcal U(-f)$。由于 $\mathcal U(0)=0\le \mathcal U(f)+\mathcal U(-f)$，有 $\mathcal L(f)\le\mathcal U(f)$。负倍数由下期望参与计算。若 $t\in\mathbb R$，令 $t^+=\max(t,0)$、$t^-=\max(-t,0)$，则

$$
\mathcal U(tf)=t^+\mathcal U(f)-t^-\mathcal L(f).
$$

$t\ge0$ 时这是正齐次性。若 $t<0$，把 $tf$ 写成 $(-t)(-f)$ 即得结论。

次可加性应用于 $f+c$，得到 $\mathcal U(f+c)\le\mathcal U(f)+c$。再将 $f$ 写为 $(f+c)+(-c)$，得到反向界，故 $\mathcal U(f+c)=\mathcal U(f)+c$。由逐点关系 $f\le g+\|f-g\|_\infty$ 和 $g\le f+\|f-g\|_\infty$，还有

$$
|\mathcal U(f)-\mathcal U(g)|\le\|f-g\|_\infty .
$$

若给定非空概率族 $Q\subseteq\Delta_\Omega$，则 $\mathcal U_Q(f)=\sup_{p\in Q}E_p[f]$ 满足定义 1.1。前两个性质由每个 $E_p$ 继承。对和取上确界得到次可加性，对非负数乘取上确界得到正齐次性。因为每个 $E_p[f]$ 都在 $f$ 的最小值和最大值之间，所以该泛函有限。取相反数可知下期望是 $\mathcal L_Q(f)=\inf_{p\in Q}E_p[f]$。

例如取 $\Omega=\{0,1\}$，用 $q$ 表示 $1$ 的概率，且允许 $q\in[a,b]\subseteq[0,1]$。若 $f(0)=u$、$f(1)=v$，则

$$
\mathcal U_Q(f)=u+b(v-u)^+-a(v-u)^-.
$$

这是对 $u+q(v-u)$ 在区间上取最大值的结果。若 $a<b$，取 $X$ 为原始读数，则 $\mathcal U_Q(X)+\mathcal U_Q(-X)=b-a$，而 $\mathcal U_Q(X-X)=0$。上期望可以对 $X$ 与 $-X$ 选用不同的概率律，因此分别取出的上界相加可能过大。

## 1.2　每个上界都有一个概率律达到

给定次线性期望 $\mathcal U$，定义其相容概率集

$$
P_{\mathcal U}=\{p\in\Delta_\Omega:E_p[g]\le \mathcal U(g)\ \text{对所有 }g\in V\}.
$$

它以同一个 $p$ 检查所有测试，不能只挑一个 $g$ 比较。关键是，对于每个关心的 $f$，能够找到一个相容的 $p$ 恰好达到 $\mathcal U(f)$。

**定理 1.2（有限样本的概率表示）。** 对定义 1.1 的 $\mathcal U$，集合 $P_{\mathcal U}$ 非空、紧且凸，并且

$$
\mathcal U(f)=\max_{p\in P_{\mathcal U}}E_p[f],
\qquad
\mathcal L(f)=\min_{p\in P_{\mathcal U}}E_p[f]
\qquad(f\in\mathbb R^\Omega).
$$

**证明。** 固定 $f\ne0$，先在它张成的一维空间定义线性泛函 $\ell(tf)=t\mathcal U(f)$。$t\ge0$ 时 $\ell(tf)=\mathcal U(tf)$。$t<0$ 时，由 $\mathcal U(f)+\mathcal U(-f)\ge0$ 得 $t\mathcal U(f)\le(-t)\mathcal U(-f)=\mathcal U(tf)$。若 $f=0$，可从零空间上的零泛函开始。于是已有一个满足 $\ell\le\mathcal U$ 的线性泛函，并在目标 $f$ 上取等号。

设它已经定义在子空间 $W\subset V$。若 $z\notin W$，要把它延拓到 $W+\mathbb R z$，只需为 $\ell(z)$ 选一个值 $c$。对任意 $w,w'\in W$，有

$$
\ell(w)+\ell(w')=\ell(w+w')\le\mathcal U(w+w')
\le \mathcal U(w-z)+\mathcal U(w'+z).
$$

移项后，每个 $\ell(w)-\mathcal U(w-z)$ 都不超过每个 $\mathcal U(w'+z)-\ell(w')$。所以可以选取

$$
\sup_{w\in W}\{\ell(w)-\mathcal U(w-z)\}\le c
\le\inf_{w'\in W}\{\mathcal U(w'+z)-\ell(w')\}.
$$

两端有限，因为 $w=0$ 提供有限下界和上界候选，而且任一左候选不超过任一右候选。令 $\widetilde\ell(w+tz)=\ell(w)+tc$。$z\notin W$ 确保表示唯一。选取 $c$ 的不等式给出 $\widetilde\ell(w+z)\le\mathcal U(w+z)$ 和 $\widetilde\ell(w-z)\le\mathcal U(w-z)$。对 $t\ne0$，把 $w+tz$ 改写成 $|t|(w/|t|+\operatorname{sgn}(t)z)$，由正齐次性得到支配关系。$t=0$ 由原假设处理。重复至多 $m$ 次就得到 $V$ 上的线性泛函 $\ell$。

支配关系在常数 $1,-1$ 上给出 $\ell(1)=1$。若 $g\ge0$，则 $-\ell(g)=\ell(-g)\le\mathcal U(-g)\le0$，故 $\ell(g)\ge0$。取 $p_i=\ell(\mathbf1_{\{\omega_i\}})$，由线性性知 $p\in\Delta_\Omega$ 且 $\ell(g)=E_p[g]$。它满足全部支配条件，故 $p\in P_{\mathcal U}$，并有 $E_p[f]=\mathcal U(f)$。这同时给出非空性和对任意 $f$ 的最大值表示。

$P_{\mathcal U}$ 是概率单纯形与一族闭半空间的交，所以闭且凸。有限维概率单纯形紧，故该交集也紧。对 $-f$ 应用最大值表示，再取相反数，即得最小值表示。

这里线性泛函的选择可以依赖目标 $f$。所有这些线性泛函受同一个 $\mathcal U$ 支配，因而各自都是相容的概率律。最大值表示并不要求其中一条概率律对每个随机变量都同时达到最大值。

## 1.3　最大值读数能辨别什么

概率族 $Q$ 可以只列出几个情景，或者已将情景之间的凸混合也纳入其中。由于 $E_p[f]$ 对 $p$ 线性，取最大读数时，凸混合与取闭包都保留每个方向上的最大读数。还能证明，若补入一个真正位于闭凸包外的概率律，总有某个测试察觉到变化。

**命题 1.3（概率闭凸包由上期望确定）。** 对任意非空 $Q\subseteq\Delta_\Omega$，$P_{\mathcal U_Q}=\overline{\operatorname{conv}}Q$。因此两组概率律给出相同的上期望，当且仅当它们有相同的闭凸包。

**证明。** 写 $K=\overline{\operatorname{conv}}Q$。线性与连续性给出 $\sup_{q\in Q}E_q[f]=\max_{q\in K}E_q[f]$，所以 $K\subseteq P_{\mathcal U_Q}$。若 $p\in\Delta_\Omega$ 且 $p\notin K$，在紧凸集 $K$ 中选距 $p$ 最近的欧氏点 $q_0$。对任意 $q\in K$，线段 $q_0+t(q-q_0)$（$0\le t\le1$）仍在 $K$。从 $t=0$ 向右看其到 $p$ 的平方距离，右导数非负，因此 $\langle p-q_0,q-q_0\rangle\le0$。

现在选测试向量 $f=p-q_0$，即第 $i$ 个状态的函数值为 $p_i-(q_0)_i$。则对所有 $q\in K$ 有 $E_q[f]\le E_{q_0}[f]$，但 $E_p[f]=E_{q_0}[f]+\|p-q_0\|^2>E_{q_0}[f]$。故 $p$ 不满足相容条件，另一个包含关系也成立。上期望的相同与闭凸包的相同由这两个包含关系和最大值表示得出。

因此 $\mathcal U_Q$ 是概率闭凸包的支撑函数，它在每个方向上读出最远的支撑值。在两个时刻的联合样本空间上，同样可以读出一个支撑函数。下一章要区分的是两种不同的构造：一次为两个读数选择概率律，或者允许第二个读数的概率选择依赖第一个读数已经取到的值。

## 习题

<div data-mb-exercise="nonlinear-01-01">

**1.1　哪个符号取哪个端点。** 在 $\Omega=\{0,1\}$ 上，允许 $1$ 的概率 $q\in[1/4,3/4]$，取 $f(0)=3$、$f(1)=-1$。求 $\mathcal U(f),\mathcal L(f),\mathcal U(-f)$，并用 $f+(-f)$ 检验次可加性是否可以取严格不等。

</div>

<div data-mb-exercise="nonlinear-01-02">

**1.2　两个输入之差的界。** 证明对任意有限样本次线性期望都有 $\mathcal L(f-g)\le\mathcal U(f)-\mathcal U(g)\le\mathcal U(f-g)$。在上一题同一个概率区间上构造一个两端均严格的例子。

</div>

<div data-mb-exercise="nonlinear-01-03">

**1.3　加入混合概率律会看到什么。** 在三个状态上令 $Q_1=\{(1,0,0),(0,1/2,1/2)\}$，再把两者的中点加入得到 $Q_2$。写出两族共同的上期望和相容概率集。找出一个测试，证明 $(0,1,0)$ 不相容。

</div>

<div data-mb-exercise="nonlinear-01-04">

**1.4　从二阶读数恢复三点概率族。** 令 $X(\omega)=\omega$，样本空间为 $\{-1,0,1\}$。设 $\mathcal U(X)=\mathcal U(-X)=0$、$\mathcal L(X^2)=1/3$、$\mathcal U(X^2)=2/3$。证明相容概率集恰由 $p_v=(v/2,1-v,v/2)$ 给出，其中 $1/3\le v\le2/3$。

</div>

<div data-mb-exercise="nonlinear-01-05">

**1.5　对数指数期望的公理检验。** 在两状态等权概率 $p$ 下，定义 $\mathcal A(f)=\log E_p[e^f]$。证明它保持常数且单调。取 $f$ 在两个状态的值为 $0,\log 3$，检验正齐次性和次可加性。

</div>
