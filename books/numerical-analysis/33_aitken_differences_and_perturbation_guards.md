# 第三十三章　Aitken 加速及读数扰动

对于误差近似按几何级数衰减的迭代序列，可利用三个相继迭代值构造极限估计。Aitken 加速借助相继的一阶差分消去几何误差主项。当二阶差分较小时，变换可能对数据误差敏感。本章讨论变换的精确性、渐近误差性质以及读数扰动下的分母条件。

## 33.1　Aitken 变换与几何误差

对实数列 $(x_n)$，记
$$
 d_n=x_{n+1}-x_n,\qquad D_n=x_{n+2}-2x_{n+1}+x_n.
$$
若 $D_n\ne0$，定义 Aitken 变换值
$$
 A_n=x_n-\frac{d_n^2}{D_n}
     =\frac{x_nx_{n+2}-x_{n+1}^2}{D_n}.
 \tag{33.1}
$$
第二个表达式由展开分子得到。若 $x_n=r+c\lambda^n$，$c\ne0$、$0<|\lambda|<1$，则 $d_n=c\lambda^n(\lambda-1)$、$D_n=c\lambda^n(\lambda-1)^2$，所以 $A_n=r$。这对正、负两种 $\lambda$ 都成立，误差交替变号不影响精确消去。

**例 33.1（三点几何误差变换）。** 若前三个显示值为 $3,5/2,9/4$，则 $d_0=-1/2$、$D_0=1/4$，得到 $A_0=2$。若真正的尾项具有公比 $1/2$，该值就是极限；若后续迭代值不满足该几何模型，$2$ 只是一项预测。三个数本身并不能确定任意收敛数列的极限。

式（33.1）是在既有数列上得到新的估计序列，不改变产生 $x_n$ 的原迭代算法。把加速结果作为下一次迭代起点将得到不同的递推，需另做分析。

## 33.2　渐近加速条件与误差首项

**命题 33.2（相邻误差商的消去）。** 设 $x_n\to r$，且从某个指标起 $e_n=x_n-r$ 非零，并满足 $e_{n+1}/e_n\to\lambda\ne1$。则式（33.1）从某个指标起有定义，且
$$
 \frac{A_n-r}{e_n}\longrightarrow0.
$$

**证明。** 写 $t_n=e_{n+1}/e_n$，则 $e_{n+2}/e_n=t_nt_{n+1}$。因此
$$
 \frac{D_n}{e_n}=1-2t_n+t_nt_{n+1}\longrightarrow(1-\lambda)^2>0.
$$
把 $x_j=r+e_j$ 代入式（33.1），得到
$$
 A_n-r=\frac{e_ne_{n+2}-e_{n+1}^2}{D_n}.
 \tag{33.2}
$$
将该式除以 $e_n$，右端等于 $(t_nt_{n+1}-t_n^2)/(1-2t_n+t_nt_{n+1})$。分子趋于零，分母趋于正数，故结论成立。

上述结论所用的比较基准为原序列的误差 $e_n$；它只保证 $A_n\to r$ 且 $A_n-r=o(e_n)$，并不意味着变换序列的相邻误差商存在或具有确定的极限。$\lambda=1$ 时，分子和分母可能同时趋零。例如 $x_n=1/(n+1)$，令 $m=n+1$，则 $d_n=-1/(m(m+1))$、$D_n=2/(m(m+1)(m+2))$，式（33.1）成为 $A_n=1/(2(m+1))$。误差渐近减半，但关于迭代指标的衰减阶不变。

**命题 33.3（固定点迭代中的二阶项）。** 设实函数 $G$ 在不动点 $r$ 的邻域内二次连续可微，记 $\lambda=G'(r)\ne1$、$c=G''(r)/2$。令 $x$ 足够接近 $r$ 且 $x\ne r$，取 $(x,G(x),G(G(x)))$ 作式（33.1），记结果为 $A(x)$。则从充分近的非根点出发该式有定义，而且
$$
 A(x)-r=-\frac{c\lambda}{1-\lambda}(x-r)^2+o((x-r)^2).
 \tag{33.3}
$$

**证明。** 令 $e=x-r$、$e_1=G(x)-r$、$e_2=G(G(x))-r$。Taylor 展开给
$$
 e_1=\lambda e+ce^2+o(e^2),\qquad
 e_2=\lambda^2e+c(\lambda+\lambda^2)e^2+o(e^2).
$$
因此 $D=e_2-2e_1+e=(1-\lambda)^2 e+O(e^2)$；在充分近且 $e\ne0$ 时它不为零。式（33.2）的分子为 $c(\lambda^2-\lambda)e^3+o(e^3)$，相除即得式（33.3）。这里只有一次组合 $G(G(x))$，由于 $G$ 连续且 $G(r)=r$，它在 $r$ 的充分小邻域内有定义，即使 $G$ 反复迭代并不收敛。

## 33.3　读数扰动与二阶差分保护

假设三个真值 $x_0,x_1,x_2$ 分别只能测到 $\widetilde x_i$，且 $|\widetilde x_i-x_i|\le\varepsilon$，其中 $\varepsilon\ge0$。用不带下标的 $d,D,A$ 表示真实三点的量，用波浪号表示读数代入式（33.1）所得的量。本节仅考虑读数的绝对误差，假定后续算术为精确运算。

**命题 33.4（可由读数检验的分母条件）。** 若 $|\widetilde D|>4\varepsilon$，则 $D$ 与 $\widetilde D$ 同号且都非零。此时
$$
 |\widetilde A-A|\le
 \varepsilon+
 \frac{4\varepsilon(|\widetilde d|+\varepsilon)}
      {|\widetilde D|-4\varepsilon}
 +\frac{4\varepsilon|\widetilde d|^2}
       {|\widetilde D|(|\widetilde D|-4\varepsilon)}.
 \tag{33.4}
$$

**证明。** 误差按一阶差分的权重 $(1,-1)$ 和二阶差分的权重 $(1,-2,1)$ 传递，给出 $|d-\widetilde d|\le2\varepsilon$、$|D-\widetilde D|\le4\varepsilon$。于是 $|D|\ge|\widetilde D|-4\varepsilon>0$，且符号不变。再用
$$
 \frac{d^2}{D}-\frac{\widetilde d^2}{\widetilde D}
 =\frac{d^2-\widetilde d^2}{D}
   +\widetilde d^2\frac{\widetilde D-D}{D\widetilde D}.
$$
由于 $|d^2-\widetilde d^2|\le2\varepsilon(2|\widetilde d|+2\varepsilon)$，加上 $x_0$ 的读数误差便得式（33.4）。

在该误差模型下，阈值 $4\varepsilon$ 不可一致减小：三个偏差的符号按 $+,-,+$ 或 $-,+,-$ 排列，可以让二阶差分恰好偏移 $4\varepsilon$ 或 $-4\varepsilon$。当 $\widetilde D$ 正好等于边界，真实二阶差分有可能为零。即使满足上述分母非零条件，式（33.4）也只证明了相对于**无读数误差的变换值**的扰动界，而不是到未知极限的误差界。估计相对于极限的误差还需要夹逼、导数界或其他收敛信息。

## 33.4　习题

<div data-mb-exercise="ch33-ex01">

**习题 33.1（三点几何序列变换）。** 令前三个值为 $7/2,11/4,25/8$。若它们确实来自同一带非零几何误差的序列，求公比和极限；再直接算 Aitken 变换核对。

</div>

<div data-mb-exercise="ch33-ex02">

**习题 33.2（两指数误差的消去）。** 设 $e_n=x_n-r=a\lambda^n+b\mu^n$，其中 $a,b>0$、$0<\mu<\lambda<1$。求 $A_n-r$ 的精确式，并证明 $(A_n-r)/\mu^n$ 有严格正的有限极限，求出它。

</div>

<div data-mb-exercise="ch33-ex03">

**习题 33.3（代数衰减序列的变换）。** 对 $x_n=1/(n+2)^2$，计算 $A_n/x_n$ 的极限。是否满足命题 33.2 的结论？说明理由。

</div>

<div data-mb-exercise="ch33-ex04">

**习题 33.4（Aitken 变换的读数误差）。** 某三点读数为 $1,1/2,1/4$。若每点误差不超过 $1/100$，用式（33.4）给出扰动上界。若改成 $1/16$，构造一组三个符合规定、但无法定义 Aitken 变换的真值。

</div>

<div data-mb-exercise="ch33-ex05">

**习题 33.5（固定点变换的二阶系数）。** 对 $G(x)=x/2+x^2$，先用命题 33.3 求从 $(x,G(x),G(G(x)))$ 得到的 $A(x)$ 的二阶首项。再令 $x=1/10$，用分数算出 $A(x)$，并判断它在根 $0$ 的哪一侧。

</div>

[本章习题解答](SOLUTIONS.md#第三十三章)
