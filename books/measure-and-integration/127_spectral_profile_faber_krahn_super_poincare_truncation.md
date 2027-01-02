# 第一百二十七章　Faber–Krahn 谱轮廓与超 Poincaré 不等式

本章通过小测度集合上受支撑限制的 Rayleigh 商定义 Faber–Krahn 型谱轮廓。利用超 Poincaré 不等式获得其下界，反之通过测试函数的截断分解恢复全局不等式，并进一步证明由谱轮廓导出半群超有界性的充分积分判据。

## 127.1 Dirichlet 形式的谱轮廓

设 $(X,\mu)$ 为概率空间，$A$ 为非负自伴算子，其保持常数的对称 Markov 半群记为 $P_t=e^{-tA}$，对应闭形式 $\mathcal E(f)=\|A^{1/2}f\|_2^2$。本章讨论实值函数，并假设该形式满足正规收缩性质：若 $f$ 属于形式域、$T:\mathbb R\to\mathbb R$ 为1-Lipschitz 且 $T(0)=0$，则 $T(f)$ 仍属于形式域并满足 $\mathcal E(T(f))\le\mathcal E(f)$。例如梯度 Dirichlet 形式和后面将研究的跳跃平方差形式均具有此性质。

对于可测集 $B$，定义支撑条件下的最小 Rayleigh 商

$$
\lambda(B)=\inf_{\substack{f\in D(A^{1/2}),\ f\ne0\\ f=0\ \text{a.e.于 }X\setminus B}}
\frac{\mathcal E(f)}{\|f\|_2^2}.
$$

如果没有这样的非零函数，取下确界为 $+\infty$。然后定义谱轮廓

$$
\Lambda(s)=\inf_{\mu(B)\le s}\lambda(B),\qquad0<s\le1.
$$

此处支撑是测度论意义下的零值条件，并不要求集合为拓扑开集。等价地可以直接对满足 $\mu(f\ne0)\le s$ 的非零形式域函数取下确界。随着 $s$ 增大，测试函数类扩大，所以 $\Lambda$ 非增；因 $P_t1=1$，由生成元定义得 $1\in D(A)$ 且 $A1=0$，故常数的形式能量为零，$\Lambda(1)=0$。

## 127.2 超 Poincaré 不等式蕴含的谱轮廓下界

假设对给定 $r>0$ 存在有限常数 $\beta(r)$，使下列不等式对所有实形式域函数成立（取常函数可知 $\beta(r)\ge1$）：

$$
\|f\|_2^2\le r\mathcal E(f)+\beta(r)\|f\|_1^2.
$$

若 $f$ 支撑于 $\mu(B)\le s$，由 Cauchy–Schwarz 不等式得 $\|f\|_1^2\le s\|f\|_2^2$。代入超 Poincaré 不等式并移项得

$$
r\mathcal E(f)\ge (1-s\beta(r))\|f\|_2^2,
$$

故只要 $s\beta(r)<1$，

$$
\boxed{\Lambda(s)\ge\frac{1-s\beta(r)}r.}
$$

若不存在满足小支撑条件的非零函数，该不等式仍按 $+\infty$ 的约定成立。若每个 $r>0$ 都有有限的 $\beta(r)$，则 $\Lambda(s)\to+\infty$ 当 $s\downarrow0$：任取 $M>0$，先取 $r=1/(2M)$，再取 $s\le1/(2\beta(r))$，即得 $\Lambda(s)\ge M$。由此得到超 Poincaré 不等式蕴含的谱轮廓增长条件。

## 127.3 截断方法与全局超 Poincaré 不等式

反之，取任意非零实形式域函数 $f$，记 $L=\|f\|_1>0$。固定 $s\in(0,1]$ 且 $\Lambda(s)>0$，定义截断高度 $b=L/s$ 及

$$
g=(|f|-b)_+,\qquad h=\min(|f|,b),\qquad |f|=g+h.
$$

由 Markov 不等式，$\mu(g\ne0)=\mu(|f|>b)\le L/b=s$。由正规收缩性质，$\mathcal E(g)\le\mathcal E(f)$。若 $\Lambda(s)$ 有限，则由谱轮廓的定义得

$$
\|g\|_2^2\le\frac{\mathcal E(f)}{\Lambda(s)}.
$$

当 $\Lambda(s)=+\infty$ 时，若 $g$ 非零，其 Rayleigh 商有限，与谱轮廓的定义矛盾，所以 $g=0$，上界仍成立，约定 $1/(+\infty)=0$。另一方面，$0\le h\le b$ 且 $h\le|f|$，故

$$
\|h\|_2^2\le bL=L^2/s.
$$

用 $(g+h)^2\le2g^2+2h^2$ 得全局不等式

$$
\boxed{\|f\|_2^2\le \frac{2}{\Lambda(s)}\mathcal E(f)+\frac2s\|f\|_1^2.}
$$

对零函数不等式亦成立。特别地，若 $\Lambda(s)\to+\infty$，对于任意 $r>0$ 选择足够小的 $s$ 使 $\Lambda(s)\ge2/r$，则超 Poincaré 不等式成立且 $\beta(r)\le2/s$。由第127.2节可知，对于满足正规收缩性质的形式，在所有正参数下成立的超 Poincaré 不等式等价于小测度集合的谱轮廓趋于无穷。

![测试函数的高、低截断分解](assets/figures/ch127-truncation-split.svg)

图127.1　在均匀概率区间 [0,1] 上取 f(x)=2x、s=3/4，截断高度 b=4/3。高值部分 g 的非零支撑为 (2/3,1]，测度为 1/3，不超过 s。低值部分 h 有统一上界 b；图示的是点态分解而非能量分解。

## 127.4 多项式型及指数型判据的定量等价

对 $\alpha>0$，假设 $\beta(r)\le K r^{-\alpha}$ 当 $0<r\le1$，其中 $K\ge1$。取足够小 $s>0$，使 $r=(2Ks)^{1/\alpha}\le1$。由第2节得

$$
\Lambda(s)\ge \tfrac12(2Ks)^{-1/\alpha}.
$$

反向若存在 $c>0$、$s_0\in(0,1]$ 使 $\Lambda(s)\ge c s^{-1/\alpha}$ 对 $0<s\le s_0$ 成立，取

$$
s=\min\bigl(s_0,(cr/2)^\alpha\bigr).
$$

则 $\Lambda(s)\ge2/r$，而 $2/s\le 2/s_0+2(2/(cr))^\alpha$。由第127.3节得 $\beta(r)\le C(1+r^{-\alpha})$。因此多项式型 Faber–Krahn 下界与相应超 Poincaré 上界在指数意义下等价。例如 $\alpha=d/2$ 时，下界为 $s^{-2/d}$，其对应第123章证明的超有界性范数上界 $B(t)\lesssim t^{-d/2}$。这里 $d=2\alpha$ 是有效尺度参数，不要求与几何维数一致。

同样可建立非多项式型的判据。例如若 $C,r_0>0$ 且 $\beta(r)\le e^{C/r}$ 对 $0<r\le r_0$，取 $r=C/\log(1/(2s))$（$s$ 足够小使其不超过 $r_0$），可得 $\Lambda(s)\ge (2C)^{-1}\log(1/(2s))$。反向若 $c>0$ 且 $\Lambda(s)\ge c\log(1/s)$ 对 $0<s\le s_0<1$ 成立，取 $s=\min(s_0,e^{-2/(cr)})$，使 $\Lambda(s)\ge2/r$，并由第3节得 $\beta(r)\le 2/s\le 2/s_0+2e^{2/(cr)}$。特别在小 $r$ 时得到指数型 $\beta(r)\lesssim e^{2/(cr)}$。下一章将证明无限 Bernoulli 乘积的谱轮廓恰为对数阶。

## 127.5 谱轮廓导出的超有界性积分判据

下面建立直接的积分判据。假设存在 $s_0\in(0,1)$，使 $\Lambda$ 在 $(0,s_0]$ 有限、正值，且

$$
J(s)=\int_0^s\frac{dv}{v\Lambda(v)}<\infty
\qquad(0<s\le s_0).
$$

由单调性，被积函数可测。因 $1/(s\Lambda(s))$ 在给定区间为正的可积函数，其积分原函数 $J$ 连续严格递增、$J(0)=0$。取非零 $f\in L^1\cap L^2$，令 $L=\|f\|_1$，$u(t)=\|P_tf\|_2^2/L^2$。由谱定理得 $u'(t)=-2\mathcal E(P_tf)/L^2$ 对 $t>0$ 成立。由 $L^1$ 收缩性及第127.3节，当 $u(t)\ge4/s_0$，取 $s=4/u(t)\le s_0$，则

$$
u(t)\le \frac{2\mathcal E(P_tf)}{L^2\Lambda(4/u(t))}+\frac{u(t)}2,\qquad
-u'(t)\ge\frac{u(t)\Lambda(4/u(t))}2.
$$

若在正时间 $t$ 仍有 $u(t)>4/s_0$，由单调性，此前的所有值也在该范围内。分离变量（或以绝对连续积分原函数作链式变换）得

$$
\frac t2\le
\int_{u(t)}^{u(0)}\frac{dw}{w\Lambda(4/w)}
\le\int_{u(t)}^\infty\frac{dw}{w\Lambda(4/w)}
=J(4/u(t)).
$$

分离变量无须假设 $\Lambda$ 光滑：在该区间 $-u'>0$，可采用单调可微变量的换元公式；该公式适用于可测被积函数。在零时间端可先从正时间 $\varepsilon$ 开始积分，再令 $\varepsilon\downarrow0$。对 $0<t<2J(s_0)$，因此

$$
u(t)\le \frac4{J^{-1}(t/2)}.
$$

若 $u(t)\le4/s_0$，因 $J^{-1}(t/2)<s_0$，上界仍成立。上述估计不依赖初值的 $L^2/L^1$ 比。由 $L^1\cap L^2$ 在 $L^1$ 中稠密而 $L^2$ 完备获得延拓，该延拓由概率空间上的 $L^2$ 至 $L^1$ 连续嵌入而与原 Markov 延拓一致。再用自伴性和半群分解 $P_{2t}=P_tP_t$，得到

$$
\|P_{2t}\|_{1\to\infty}
\le \|P_t\|_{1\to2}^2
\le \frac4{J^{-1}(t/2)} .
$$

更长时间由收缩性和半群律得到有限上界。因此该判据蕴含超有界性。对幂型轮廓，$J(s)\lesssim s^{1/\alpha}$ 与上一节相符；若 $\Lambda(s)$ 与 $\log(1/s)$ 同阶，则该积分在零端发散，所以这一充分条件失效。不能仅由 $\Lambda(s)$ 趋无穷便断言具有半群超有界性。

## 127.6 习题

<div data-mb-exercise="ch127-ex01">

由超 Poincaré 和小支撑 Cauchy–Schwarz 证明谱轮廓下界，并推得 $\Lambda(s)\to\infty$。

</div>

<div data-mb-exercise="ch127-ex02">

用截断 $g=(|f|-L/s)_+$ 推导全局不等式，特别处理 $\Lambda(s)=+\infty$ 的情形。

</div>

<div data-mb-exercise="ch127-ex03">

证明多项式型谱轮廓与超 Poincaré 上界互相推出，验证参数 $\alpha=d/2$ 的指数。

</div>

<div data-mb-exercise="ch127-ex04">

证明指数型超 Poincaré 上界和对数谱轮廓下界互相推出（常数允许不同），并说明 $J$ 积分对于恰为对数阶的轮廓为何发散。

</div>

<div data-mb-exercise="ch127-ex05">

推导谱轮廓积分判据的微分不等式和反函数表示的半群上界；对 $\Lambda(s)=c s^{-1/\alpha}$ 的小尺度模型求相应短时幂次。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十七章)
