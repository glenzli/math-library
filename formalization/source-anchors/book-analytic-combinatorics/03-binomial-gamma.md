# #h-6f1b4ea441c8c682 非整数实幂的精确 Taylor 系数与 Gamma 比值

命题 #h-3fb646c75f9beafc（命题 4.2，精确系数与符号）：对每个非整数实数 $\alpha$，在复单位圆盘中取 $f_\alpha(z)=\exp(\alpha\log(1-z))$。其 Taylor 系数为 $a_n(\alpha)=(-1)^n\binom{\alpha}{n}=\prod_{j=0}^{n-1}(j-\alpha)/n!$。负实参数时全正；$m<\alpha<m+1$ 时，$(-1)^{\min(n,m+1)}a_n(\alpha)>0$。

命题 #h-2324dbad46aa5a89（命题 4.4，精确的 Gamma 比值）：对上述每个非整数参数与 $n\geq0$，有 $a_n(\alpha)=\Gamma(n-\alpha)/(\Gamma(-\alpha)\Gamma(n+1))$。

习题 #h-4dd2803eeda937a9（练习 4.2）：对 $n\geq1$，$a_n(\alpha+1)=a_n(\alpha)-a_{n-1}(\alpha)=-(\alpha+1)a_{n-1}(\alpha)/n$；只使用定理 4.6 在参数 $\alpha$ 处的结论，求下一参数的极限。

解答 #h-0d896226a59f1130（对应 @h-4dd2803eeda937a9）：精确差分成立；在题目明确允许的输入 $n^{\alpha+1}a_n(\alpha)\to1/\Gamma(-\alpha)$ 下，$n^{\alpha+2}a_n(\alpha+1)\to1/\Gamma(-\alpha-1)$。由 Euler 的 Gamma 极限公式进一步无条件证明该输入，因而习题的两个等式和极限全部成立。

定理 #h-68a513d06fc7ea5e（定理 4.6 的已证部分）：对每个非整数实参数，$n^{\alpha+1}a_n(\alpha)\to1/\Gamma(-\alpha)$，该常数非零，且符号与原定理一致；原定理的相对余项 $O(n^{-1})$ 尚未形式化，故本条仅记 partial。
