# #h-cc60ae133da28929 Maxwell 松弛谱的尾部和初始斜率

习题 #h-1acab38d7b1442fb（从尾部和初始斜率读谱）。 已知一个有限并联 Maxwell 模型合并同速率支路后恰有两项，且
$$
G(0)=8,\qquad \lim_{t\to\infty}G(t)=1,\qquad
\lim_{t\to\infty} e^{t/4}[G(t)-1]=3,\qquad
G'(0^+)=-\frac{19}{4}.
$$
求并联弹簧的模量，以及实现这两项所需的两条支路的模量与黏度。说明第三个条件为什么能确定较慢的衰减率。

解答 #h-e00e99754f882af1（对应 @h-1acab38d7b1442fb）。 由命题 3.2，并联弹簧的模量就是长时极限，故 $E_\infty=1$。按命题 3.4，把剩余两项写成
$$
G(t)-1=c_{\mathrm{s}}e^{-\lambda_{\mathrm{s}}t}
+c_{\mathrm{f}}e^{-\lambda_{\mathrm{f}}t},
\qquad 0<\lambda_{\mathrm{s}}<\lambda_{\mathrm{f}},
\qquad c_{\mathrm{s}},c_{\mathrm{f}}>0.
$$
乘以 $e^{t/4}$ 并提取慢项的指数因子，得到
$$
e^{(1/4-\lambda_{\mathrm{s}})t}
\left(c_{\mathrm{s}}+c_{\mathrm{f}}e^{-(\lambda_{\mathrm{f}}-\lambda_{\mathrm{s}})t}\right).
$$
括号趋于 $c_{\mathrm{s}}>0$。若 $\lambda_{\mathrm{s}}>1/4$，整个式子趋于零；若 $\lambda_{\mathrm{s}}<1/4$，整个式子趋于正无穷。因此极限为 $3$ 要求 $\lambda_{\mathrm{s}}=1/4$，并给出 $c_{\mathrm{s}}=3$。

由 $G(0)=8$ 得 $c_{\mathrm{f}}=8-1-3=4$。在 $t=0$ 取右导数，
$$
-\frac{19}{4}=-\frac34-4\lambda_{\mathrm{f}},
$$
故 $\lambda_{\mathrm{f}}=1$。按命题 3.4 的构造，模量是权重，黏度是权重除以衰减率。因此慢支路取 $(E,\eta)=(3,12)$，快支路取 $(E,\eta)=(4,4)$。
