# 第三十六章　二次 Casimir 如何在上链上造出收缩同伦

本书第六章曾用 Casimir 将有限维迹零矩阵表示拆成不可约块。它还有一个更强的用途：若系数模不含平凡表示，那么从括号与系数作用写出的整个 Lie 代数上链复形都可以收缩。这个结论不仅说明一次导子为什么来自零次向量，还给每一个更高次闭链一个明确的原像。关键是把指标收缩与系数作用搭成二次算子，再利用迹配对的括号不变性使多余的两组项抵消。

## 36.1　Chevalley–Eilenberg 微分与插入

设 $\mathfrak g$ 是有限维复 Lie 代数，$V$ 是有限维左模，记作用为 $\rho(x)$。上链空间 $C^p(\mathfrak g,V)=\operatorname{Hom}(\bigwedge^p\mathfrak g,V)$。对 $\varphi\in C^p$，微分采用如下约定：
$$
 \begin{aligned}
 (d\varphi)(x_0,\ldots,x_p)
 &=\sum_{i=0}^p(-1)^i\rho(x_i)
      \varphi(x_0,\ldots,\widehat{x_i},\ldots,x_p)\\
 &\quad+\sum_{0\le i<j\le p}(-1)^{i+j}
      \varphi([x_i,x_j],x_0,\ldots,\widehat{x_i},\ldots,
                                  \widehat{x_j},\ldots,x_p).
 \end{aligned}
 \tag{36.1}
$$
帽表示省略。$d^2=0$ 来自表示关系与 Jacobi 恒等式（《同调代数》第二十八、二十九章）。在度零 $C^0=V$，有 $(dv)(x)=\rho(x)v$。定义插入算子 $\iota_x:C^p\to C^{p-1}$：
$$
 (\iota_x\varphi)(y_1,\ldots,y_{p-1})=\varphi(x,y_1,\ldots,y_{p-1}),
$$
在零次取零。$\rho(x)$ 也记只作用于上链值的算子，度数为零。另令 $L_x^{\mathrm{arg}}$ 表示只作用于自变量的导子：
$$
 (L_x^{\mathrm{arg}}\varphi)(y_1,\ldots,y_p)
   =-\sum_{j=1}^p\varphi(y_1,\ldots,[x,y_j],\ldots,y_p).
$$

**引理 36.1（带系数的 Cartan 恒等式）。** 对每个 $x\in\mathfrak g$，
$$
 d\iota_x+\iota_x d=\rho(x)+L_x^{\mathrm{arg}} .
 \tag{36.2}
$$

**证明。** 展开 $\iota_x d\varphi$ 时，给 (36.1) 的第一自变量取 $x$，余下依次是 $y_1,\ldots,y_p$。系数作用中 $i=0$ 的项为 $\rho(x)\varphi(y_1,\ldots,y_p)$；其余系数作用的符号与 $d\iota_x\varphi$ 中对应项相反。对于只涉及 $y_i,y_j$ 的括号项，比较两个展开时要把 $x$ 与居首的括号交换一次，故它们也恰抵消。最后，涉及 $x,y_j$ 的括号在 $\iota_x d\varphi$ 出现一次；将该括号从首位移至第 $j$ 个位置使符号成为负，正好得到 $L_x^{\mathrm{arg}}$。零次情形由 $d v$ 的定义也成立。$\square$

## 36.2　用不变双线性配对抵消自变量作用

假定 $\mathfrak g$ 带一个非退化对称不变双线性型 $B$，即 $B([x,y],z)+B(y,[x,z])=0$。取一组基 $T_i$ 与关于 $B$ 的对偶基 $T^i$。记
$$
 C_V=\sum_i\rho(T_i)\rho(T^i),\qquad
 s=\sum_i\rho(T_i)\iota_{T^i}:C^p\to C^{p-1}.
 \tag{36.3}
$$
这里 $C_V$ 作用在系数上而非自变量上。两算子都不依赖基，由第六章的逆配对张量 $\sum_iT_i\otimes T^i$ 唯一性得到。

**定理 36.2（Casimir 上链同伦）。** 在每个次数上均成立
$$
 ds+sd=C_V .
 \tag{36.4}
$$

**证明。** 另选任一组基 $X_a$，记 $X_a^\ast$ 为普通线性对偶一形式。它与 $B$ 对偶的基有不同作用，特用不同记号。设 $\varepsilon_a$ 为外乘 $X_a^\ast$ 的算子。对上链有 $d=d_{\mathrm{arg}}+\sum_a\varepsilon_a\rho(X_a)$，其中 $d_{\mathrm{arg}}$ 仅含括号项。故
$$
 [d,\rho(T_i)]=\sum_a\varepsilon_a\rho([X_a,T_i]).
$$
另一方面，
$$
 L_y^{\mathrm{arg}}=-\sum_a\varepsilon_a\iota_{[y,X_a]} .
$$
这一式在 $(y_1,\ldots,y_p)$ 上展开楔乘和插入，恰挨个替换一个自变量；符号由插入的括号移到该变量的位置抵消楔乘符号而留下整体负号。

将 (36.3) 展开，用 (36.2)，得到
$$
 \begin{aligned}
 ds+sd
 &=\sum_i\rho(T_i)(d\iota_{T^i}+\iota_{T^i}d)
       +\sum_i[d,\rho(T_i)]\iota_{T^i}\\
 &= C_V-\sum_{i,a}\varepsilon_a\rho(T_i)\iota_{[T^i,X_a]}
         +\sum_{i,a}\varepsilon_a\rho([X_a,T_i])\iota_{T^i}.
 \end{aligned}
$$
由不变性及非退化性，第六章的逆配对张量满足
$$
 \sum_i([X_a,T_i]\otimes T^i+T_i\otimes[X_a,T^i])=0 .
$$
对前后两张量因子分别作用 $\rho,\iota$，再乘 $\varepsilon_a$；由于 $[X_a,T^i]=-[T^i,X_a]$，上式末两重和相消。恰余 $C_V$，得到 (36.4)。$\square$

$C_V$ 与全部 $\rho(x)$ 交换（第六章中心性证明在任意这样的 $B$ 成立），故在上链复形上与 $d$ 交换。如果 $C_V$ 可逆，令 $h=C_V^{-1}s$，则
$$
 dh+hd=I.
$$
特别对于任一闭链 $\varphi$，有 $\varphi=d(h\varphi)$，这就是一个可计算的原像公式。零次闭链亦只能为零，因为零次 $h=0$ 及 $d\varphi=0$。

## 36.3　在迹零矩阵代数中推出所有非平凡系数的消失

令 $\mathfrak g=\mathfrak{sl}_n(\mathbb C)$，$n\ge2$，且 $B(x,y)=\operatorname{tr}(xy)$。第六章已证明有限维模完全可约，并计算不可约最高权 $\lambda$ 上的 $C_V$ 标量为 $(\lambda,\lambda+2\delta)$；在支配整权上非负，仅平凡表示时等于零。故有如下结论。

**推论 36.3（非平凡系数的全次数消失）。** 若 $V$ 没有非零不变向量，则 $H^p(\mathfrak g,V)=0$ 对所有 $p\ge0$。一般有限维模可分解 $V=V^\mathfrak g\oplus W$，其中 $W$ 是非平凡不可约模的直和，并有
$$
 H^p(\mathfrak g,V)\simeq
 H^p(\mathfrak g,\mathbb C)\otimes V^\mathfrak g .
 \tag{36.5}
$$
这里 $V^\mathfrak g=\{v:\rho(x)v=0\text{ 对所有 }x\}$。

**证明。** 完全可约性给此分解。$C_V$ 在 $W$ 的每个不可约直和因子上为非零标量，所以 $C_W$ 可逆，定理 36.2 的同伦消去全部上同调。在平凡模部分，系数作用为零，(36.1) 仅含括号微分，故该复形为平凡标量复形与 $V^\mathfrak g$ 的张量积。两部分合并得结论。$\square$

这个结果是已有 Casimir 完全可约理论的上同调后果，不需要重做最高权分类。对于任一一次闭链 $b:\mathfrak g\to W$，具体原像为
$$
 v=C_W^{-1}\sum_i\rho(T_i)b(T^i),\qquad
 b(x)=\rho(x)v.
 \tag{36.6}
$$
对于高次闭链，用相同 $h$ 插入 $T^i$ 后再作用于值，便直接求得降一次的原像。有关这一 Casimir 消失方法可参阅 [Weber, Lie Algebra Cohomology III](https://www2.math.upenn.edu/~brweber/Courses/2013/Math651/Notes/L6_LieAlgCohIII.pdf#page=3)；本章的证明只用已建立的迹零矩阵情形及给定不变配对的显式同伦。

不可把推论中的「无不变向量」删掉。以 $\mathfrak{sl}_2$ 的平凡系数为例，$C_\mathbb C=0$，同伦式不能消去上同调。记 $E,F,H$ 为标准基，括号 $[E,F]=H,[H,E]=2E,[H,F]=-2F$。在平凡系数上 $d:C^1\to C^2$ 为 $\alpha\mapsto-\alpha([\, ,\,])$。三对基元素的括号张成全部 $\mathfrak{sl}_2$，这给单射；源、目标均三维，因此也是满射。$d^2=0$ 又令 $d:C^2\to C^3$ 为零。于是
$$
 H^0(\mathfrak{sl}_2,\mathbb C)=\mathbb C,\quad
 H^1=H^2=0,\quad H^3(\mathfrak{sl}_2,\mathbb C)=\mathbb C.
$$
三次上同调确实存在，而非 Casimir 同伦在所有系数上都成立为恒等收缩。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在 $\mathfrak{sl}_2$ 的自然二元模中，取 $v=(1,2)^t$ 及闭链 $b(x)=xv$。利用迹配对对偶基 $F,E,H/2$，按 (36.6) 实际计算原像，并核对其 Casimir 标量。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 设 $\mathfrak g=\mathfrak{sl}_n$，$V=\mathfrak g$ 为伴随模。说明任何导子 $D:\mathfrak g\to\mathfrak g$ 是一次闭链，并从 (36.6) 写出一个把它表达为内导子的矩阵。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 对 $\mathfrak{sl}_2$ 模 $V=\mathbb C^2_{\mathrm{triv}}\oplus\operatorname{Sym}^3(\mathbb C^2)$，计算所有上同调群的维数。指出 Casimir 在两直和分量上的标量。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 对具有不变对称双线性型 $B$ 的任何 Lie 代数，证明三次标量上链 $\chi(x,y,z)=B(x,[y,z])$ 交错且闭合。再令 $\mathfrak g=\mathfrak{sl}_n$、$B=\operatorname{tr}(xy)$，通过限制到左上 $2\times2$ 的 $\mathfrak{sl}_2$ 证明 $[\chi]\ne0$。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 若 $\mathfrak g=\mathbb C x$ 为一维交换 Lie 代数，$B(x,x)=1$，$V=\mathbb C^2$ 上作用为 $\rho(x)=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，求 Casimir、$H^0$ 与 $H^1$。定理 36.2 为何仍成立，却不能推出消失？

</div>
